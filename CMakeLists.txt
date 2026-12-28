cmake_minimum_required(VERSION 3.16)
project(zc C)

set(CMAKE_C_STANDARD 11)
set(CMAKE_C_STANDARD_REQUIRED ON)
set(CMAKE_C_EXTENSIONS OFF)

set(ZC_SIMD "AUTO" CACHE STRING "SIMD mode: AUTO, PORTABLE, AVX2, NEON, SCALAR")
set_property(CACHE ZC_SIMD PROPERTY STRINGS AUTO PORTABLE AVX2 NEON SCALAR)

set(ZC_SIMD_FLAGS "")
string(TOLOWER "${CMAKE_SYSTEM_PROCESSOR}" _zc_arch)
if(ZC_SIMD STREQUAL "SCALAR" OR ZC_SIMD STREQUAL "PORTABLE")
  if(CMAKE_C_COMPILER_ID MATCHES "Clang|GNU")
    if(_zc_arch MATCHES "^(x86_64|amd64|i[3-6]86)$")
      list(APPEND ZC_SIMD_FLAGS -mno-avx2)
    endif()
  endif()
elseif(ZC_SIMD STREQUAL "AVX2")
  if(MSVC)
    list(APPEND ZC_SIMD_FLAGS /arch:AVX2)
  else()
    list(APPEND ZC_SIMD_FLAGS -mavx2 -mfma)
  endif()
elseif(ZC_SIMD STREQUAL "NEON")
  if(_zc_arch MATCHES "^arm" AND NOT _zc_arch MATCHES "64")
    list(APPEND ZC_SIMD_FLAGS -mfpu=neon)
  endif()
else() # AUTO
  if(_zc_arch MATCHES "^(x86_64|amd64)$")
    if(MSVC)
      list(APPEND ZC_SIMD_FLAGS /arch:AVX2)
    else()
      list(APPEND ZC_SIMD_FLAGS -mavx2)
    endif()
  endif()
endif()

add_library(zc_runtime_headers INTERFACE)
target_include_directories(zc_runtime_headers INTERFACE "${CMAKE_CURRENT_SOURCE_DIR}/csrc")
if(MSVC)
  target_compile_options(zc_runtime_headers INTERFACE /O2 /W4 ${ZC_SIMD_FLAGS})
else()
  target_compile_options(zc_runtime_headers INTERFACE -O3 -Wall -Wextra -Werror ${ZC_SIMD_FLAGS})
endif()

find_package(Threads REQUIRED)

enable_testing()

foreach(t IN ITEMS
    test_region_dps
    test_aara_stack
    test_inplace_mutation
    test_recursion_closures
    test_certified_flat_comp
    test_bipolar_zipper_logaara
    test_structured_concurrency
    test_algebraic_layout
    test_farkas_cert
    test_farkas_cert_gen
    test_multi_bipolar
    test_magic_div_simd
    test_magic_div_gen
    test_syscall_batch
    test_boot_arena
    test_io_uring
    test_dataplane
    test_syscall_math
    test_vmem
    test_nvme_ring
    test_dma_uma
    test_par_for
    test_packed_compact
    test_vm_graph
    test_ai_fabric
    test_ai_infer
    test_cldms
    test_dbsp_table
    test_ebpf_gen
    test_gpu_runtime
    test_quorum_spectral
    test_sim_dst
    test_subbit_codec
    test_ultra_mem
    test_gguf_llm
    test_jev_mor
    test_sparse_sdf
    test_spectral_cert
    test_supercore
    test_tree_monoid
    test_trop_lens
    test_clifford_vq
    test_leech_vq
    test_walsh_delsarte
    test_frame_sync_v1
    test_late_reproj_v2
    test_nnue_q20
    test_blackbox_pacer_mmu
    test_holographic_eval
    test_interaction_swarm
    test_virtio_vrooom
    test_module_cjo
    test_posix_fastpipe
    test_posix_fastfork
    test_posix_fastipc
    test_posix_fastsync
    test_posix_fasttmp
    test_runara_2d
    test_zword_store
    test_qr_oracle
    test_layered_2d
    test_slice_qr
    test_word_cert_tcb
    test_qr_int_transformer_w7
    test_real_ebpf_vm
    test_mm333_worldrec
    test_hetero_mda
    test_zc_xmas_accel
    test_mirror_ring_and_hadamard)
  add_executable(${t} "csrc/${t}.c")
  target_link_libraries(${t} PRIVATE zc_runtime_headers)
  if(t STREQUAL "test_structured_concurrency" OR t STREQUAL "test_dataplane"
     OR t STREQUAL "test_dma_uma" OR t STREQUAL "test_par_for"
     OR t STREQUAL "test_ai_fabric" OR t STREQUAL "test_ai_infer"
     OR t STREQUAL "test_gpu_runtime" OR t STREQUAL "test_gguf_llm"
     OR t STREQUAL "test_supercore" OR t STREQUAL "test_posix_fastpipe"
     OR t STREQUAL "test_posix_fastipc" OR t STREQUAL "test_posix_fastsync"
     OR t STREQUAL "test_hetero_mda")
    target_link_libraries(${t} PRIVATE Threads::Threads)
  endif()
  if(WIN32 AND (t STREQUAL "test_syscall_batch" OR t STREQUAL "test_io_uring" OR t STREQUAL "test_dataplane"))
    target_link_libraries(${t} PRIVATE ws2_32)
  endif()
  if(MSVC)
    target_compile_options(${t} PRIVATE /UNDEBUG)
  else()
    target_compile_options(${t} PRIVATE -UNDEBUG)
    if(t STREQUAL "test_algebraic_layout" OR t STREQUAL "test_farkas_cert"
       OR t STREQUAL "test_farkas_cert_gen"
       OR t STREQUAL "test_multi_bipolar" OR t STREQUAL "test_magic_div_simd"
       OR t STREQUAL "test_magic_div_gen" OR t STREQUAL "test_syscall_batch"
       OR t STREQUAL "test_boot_arena" OR t STREQUAL "test_io_uring"
       OR t STREQUAL "test_dataplane" OR t STREQUAL "test_syscall_math"
       OR t STREQUAL "test_vmem" OR t STREQUAL "test_nvme_ring"
       OR t STREQUAL "test_dma_uma" OR t STREQUAL "test_par_for"
       OR t STREQUAL "test_packed_compact" OR t STREQUAL "test_vm_graph"
       OR t STREQUAL "test_ai_fabric" OR t STREQUAL "test_ai_infer"
       OR t STREQUAL "test_cldms" OR t STREQUAL "test_dbsp_table"
       OR t STREQUAL "test_ebpf_gen"
       OR t STREQUAL "test_gpu_runtime" OR t STREQUAL "test_quorum_spectral"
       OR t STREQUAL "test_sim_dst" OR t STREQUAL "test_subbit_codec"
       OR t STREQUAL "test_ultra_mem" OR t STREQUAL "test_gguf_llm"
       OR t STREQUAL "test_jev_mor" OR t STREQUAL "test_sparse_sdf"
       OR t STREQUAL "test_spectral_cert" OR t STREQUAL "test_supercore"
       OR t STREQUAL "test_tree_monoid" OR t STREQUAL "test_trop_lens"
       OR t STREQUAL "test_clifford_vq" OR t STREQUAL "test_leech_vq"
       OR t STREQUAL "test_walsh_delsarte"
       OR t STREQUAL "test_frame_sync_v1" OR t STREQUAL "test_late_reproj_v2"
       OR t STREQUAL "test_nnue_q20" OR t STREQUAL "test_blackbox_pacer_mmu"
       OR t STREQUAL "test_holographic_eval"
       OR t STREQUAL "test_interaction_swarm"
       OR t STREQUAL "test_virtio_vrooom"
       OR t STREQUAL "test_posix_fastpipe"
       OR t STREQUAL "test_posix_fastfork"
       OR t STREQUAL "test_posix_fastipc"
       OR t STREQUAL "test_posix_fastsync"
       OR t STREQUAL "test_posix_fasttmp"
       OR t STREQUAL "test_runara_2d"
       OR t STREQUAL "test_zword_store"
       OR t STREQUAL "test_qr_oracle"
       OR t STREQUAL "test_layered_2d"
       OR t STREQUAL "test_slice_qr"
       OR t STREQUAL "test_word_cert_tcb"
       OR t STREQUAL "test_qr_int_transformer_w7"
       OR t STREQUAL "test_real_ebpf_vm"
       OR t STREQUAL "test_mm333_worldrec"
       OR t STREQUAL "test_zc_xmas_accel"
       OR t STREQUAL "test_mirror_ring_and_hadamard"
       OR t STREQUAL "test_hetero_mda")
      target_compile_options(${t} PRIVATE -Wpedantic)
    endif()
  endif()
  if(NOT WIN32)
    target_link_libraries(${t} PRIVATE m)
  endif()
  add_test(NAME ${t} COMMAND ${t})
  set_tests_properties(${t} PROPERTIES TIMEOUT 60)
endforeach()

if(NOT WIN32)
  foreach(t IN ITEMS
      test_memory_arenas
      test_bridge_shm
      test_plat_state
      test_capsule_v3
      test_fiber_dyn
      test_silicon_dialect
      test_sovereign_stack
      test_sovereign_v3_native)
    add_executable(${t} "csrc/${t}.c")
    target_link_libraries(${t} PRIVATE zc_runtime_headers Threads::Threads m)
    target_compile_options(${t} PRIVATE -UNDEBUG -Wpedantic)
    add_test(NAME ${t} COMMAND ${t})
    set_tests_properties(${t} PROPERTIES TIMEOUT 60)
  endforeach()
endif()

add_executable(test_zclang_rt
  csrc/test_zclang_rt.c
  csrc/zclang_ffi_helpers.c
  csrc/zclang_std_shim.c)
target_link_libraries(test_zclang_rt PRIVATE zc_runtime_headers Threads::Threads)
if(MSVC)
  target_compile_options(test_zclang_rt PRIVATE /UNDEBUG)
else()
  target_compile_options(test_zclang_rt PRIVATE -UNDEBUG)
endif()
if(WIN32)
  target_link_libraries(test_zclang_rt PRIVATE ws2_32)
else()
  target_link_libraries(test_zclang_rt PRIVATE m)
endif()
add_test(NAME test_zclang_rt COMMAND test_zclang_rt)
set_tests_properties(test_zclang_rt PROPERTIES TIMEOUT 60)

add_executable(zc-native native_zc/zc_native.c)
if(MSVC)
  target_compile_options(zc-native PRIVATE /O2 /W4 /UNDEBUG)
else()
  target_compile_options(zc-native PRIVATE -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG)
endif()

if(NOT WIN32)
  add_executable(test_zc_native native_zc/test_zc_native.c)
  target_compile_options(test_zc_native PRIVATE -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG)
  add_dependencies(test_zc_native zc-native)
  add_test(
    NAME test_zc_native
    COMMAND test_zc_native
    WORKING_DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}"
  )
  set_tests_properties(test_zc_native PROPERTIES
    ENVIRONMENT "ZC_NATIVE_BIN=$<TARGET_FILE:zc-native>"
    TIMEOUT 60
  )
endif()

find_package(Python3 COMPONENTS Interpreter REQUIRED)
add_test(
  NAME test_zclang_e2e
  COMMAND Python3::Interpreter -B "${CMAKE_CURRENT_SOURCE_DIR}/python/test_zclang_e2e.py"
  WORKING_DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}"
)
set_tests_properties(test_zclang_e2e PROPERTIES TIMEOUT 900)
