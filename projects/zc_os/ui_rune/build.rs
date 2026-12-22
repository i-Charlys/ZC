use std::path::PathBuf;

fn main() {
    let manifest_dir = PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").unwrap());
    let build_dir = manifest_dir.join("..").join("build");
    println!("cargo:rustc-link-search=native={}", build_dir.display());
    println!("cargo:rustc-link-lib=static=zcos_kernel");
    println!("cargo:rerun-if-changed={}", build_dir.join("libzcos_kernel.a").display());
    println!("cargo:rerun-if-changed={}", build_dir.join("zcos_kernel.lib").display());
    println!("cargo:rerun-if-changed={}", manifest_dir.join("..").join("src").join("zcos_kernel_ffi.c").display());
    println!("cargo:rerun-if-changed={}", manifest_dir.join("..").join("src").join("zcos_math.zc").display());
}
