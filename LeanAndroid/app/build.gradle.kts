plugins {
    id("com.android.application")
}

android {
    namespace = "kr.leanj.editor"
    compileSdk = 36

    defaultConfig {
        applicationId = "kr.leanj.editor"
        minSdk = 30
        targetSdk = 36
        versionCode = 3
        versionName = "0.2-lean4.15"
    }
    buildTypes {
        release {
            isMinifyEnabled = false
        }
    }
    compileOptions {
        sourceCompatibility = JavaVersion.VERSION_17
        targetCompatibility = JavaVersion.VERSION_17
    }
    // 이미 압축된 데이터는 다시 압축하지 않음
    androidResources {
        noCompress += listOf("zip", "001", "002", "003")
    }
}
