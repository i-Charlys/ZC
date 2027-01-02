int main(void)
{
    const char *text = "{\"name\":\"A\\u0001B\",\"values\":[0.1,1e-300,9.999999999999999e-5],\"nested\":{\"x\":true}}";
    const char *strings[2] = { "alpha", "beta" };
    char pre[1024] = { 0 };
    char mini[512] = " { \"a\" : 1, /* comment */ \"b\" : [ true, 0.1 ] } ";
    cJSON *root = cJSON_Parse(text);
    cJSON *name = NULL;
    cJSON *values = NULL;
    cJSON *element = NULL;
    cJSON *duplicate = NULL;
    cJSON *array = NULL;
    char *printed = NULL;
    char *array_printed = NULL;
    int k = 0;
    if (root == NULL) {
        printf("parse_fail\n");
        return 1;
    }
    name = cJSON_GetObjectItem(root, "name");
    values = cJSON_GetObjectItem(root, "values");
    printf("name=%s\n", cJSON_GetStringValue(name));
    cJSON_ArrayForEach(element, values) {
        printf("value=%.17g\n", element->valuedouble);
    }
    cJSON_AddNumberToObject(root, "added", 0.3);
    cJSON_DeleteItemFromObject(root, "nested");
    duplicate = cJSON_Duplicate(root, 1);
    printf("compare=%d\n", (int)cJSON_Compare(root, duplicate, 1));
    printed = cJSON_Print(root);
    printf("json=%s\n", printed);
    printf("pre=%d,", (int)cJSON_PrintPreallocated(root, pre, (int)sizeof(pre), 0));
    printf("%s\n", pre);
    cJSON_Minify(mini);
    printf("mini=%s\n", mini);
    printf("version=%s\n", cJSON_Version());
    array = cJSON_CreateStringArray(strings, 2);
    array_printed = cJSON_Print(array);
    printf("array=%s\n", array_printed);
    cJSON_free(array_printed);
    cJSON_Delete(array);
    cJSON_free(printed);
    cJSON_Delete(duplicate);
    cJSON_Delete(root);
    for (k = 0; k < 4; k++) {
        cJSON *tmp = cJSON_Parse(text);
        if (tmp == NULL) {
            printf("repeat_fail=%d\n", k);
            return 2;
        }
        cJSON_Delete(tmp);
    }
    printf("done=%d\n", k);
    return 0;
}
