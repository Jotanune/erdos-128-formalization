import Bound23.Data
import Bound23.Factors.Mat000
import Bound23.Factors.Mat016
import Bound23.Factors.Mat025
import Bound23.Factors.Mat029
import Bound23.Factors.Mat030

namespace L128.Bound23.Bank
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option Elab.async false
def field200 : Field := ⟨4,117966856,9,48,⟨4,0x876543210⟩,⟨7,0x6000000000000060⟩,.square ⟨21,0x13c7fd5146e0b97845cbc2b6d0e172f0adb4396da1c4777c⟩⟩
theorem good200 : field200.Valid := ⟨by decide +kernel,trivial⟩
def field201 : Field := ⟨4,0,16,48,⟨4,0xfedcba9876543210⟩,⟨7,0x817afe0⟩,.square ⟨20,0xf04eba94c2a910c40f01f04eca94c1a910b40f0200000000000000000000⟩⟩
theorem good201 : field201.Valid := ⟨by decide +kernel,trivial⟩
def field202 : Field := ⟨4,16909320,9,48,⟨4,0x8070600543210⟩,⟨7,0xc183060⟩,.square ⟨21,0xcbba969ffc32eec5a80000000530e1e9871000000⟩⟩
theorem good202 : field202.Valid := ⟨by decide +kernel,trivial⟩
def field203 : Field := ⟨4,50531340,7,48,⟨3,0x6005004688⟩,⟨7,0x1830600000039⟩,.square ⟨21,0x5c216cb9ac65cd63355af22c379161bcbbeb2⟩⟩
theorem good203 : field203.Valid := ⟨by decide +kernel,trivial⟩
def field204 : Field := ⟨4,67633152,12,48,⟨4,0xba9876543210⟩,⟨7,0x1830600000060⟩,.square ⟨21,0x8b56c26a5cd352e64cd9a7f5b099fd70cfeb87d30d199b6086a004350000b92⟩⟩
theorem good204 : field204.Valid := ⟨by decide +kernel,trivial⟩
def field205 : Field := ⟨4,84542472,8,48,⟨3,0x1c602c688⟩,⟨7,0xc1800000180056⟩,.square ⟨21,0xb08392a857861b764945704ba8067b8d4a2bedd8fd⟩⟩
theorem good205 : field205.Valid := ⟨by decide +kernel,trivial⟩
def field206 : Field := ⟨4,101189632,10,48,⟨4,0x9876543210⟩,⟨7,0x306000000000000060⟩,.square ⟨21,0x701a72967f71df2020414b5494526822d525149a09f2a6034222⟩⟩
theorem good206 : field206.Valid := ⟨by decide +kernel,trivial⟩
def field207 : Field := ⟨4,117966856,9,48,⟨4,0x876543210⟩,⟨7,0x6000000000000060⟩,.square ⟨21,0x13f2214281c032fe8197f4b6200065fd2d88016c400896b0⟩⟩
theorem good207 : field207.Valid := ⟨by decide +kernel,trivial⟩
def field208 : Field := ⟨4,0,16,48,⟨4,0xfedcba9876543210⟩,⟨7,0x1900000170069260⟩,.square ⟨21,0x7f8f31497887838c271ee1ac710ab44879e04874ec1cf540a1310720fc872d01f81e21d7490dc3d042cd⟩⟩
theorem good208 : field208.Valid := ⟨by decide +kernel,trivial⟩
def field209 : Field := ⟨4,16909320,9,48,⟨4,0x8070600543210⟩,⟨7,0x60c1830600000000⟩,.square ⟨21,0x1b05d5003f918f07400fe463c1d4b8ae05b6482db2457c70⟩⟩
theorem good209 : field209.Valid := ⟨by decide +kernel,trivial⟩
def field210 : Field := ⟨4,50531340,7,48,⟨3,0x6005004688⟩,⟨7,0xc183046⟩,.square ⟨21,0x1c41d0b5e885af44c47a897bd84bdec2bf6f0⟩⟩
theorem good210 : field210.Valid := ⟨by decide +kernel,trivial⟩
def field211 : Field := ⟨4,67633152,12,48,⟨4,0xba9876543210⟩,⟨7,0x1830600000060⟩,.square ⟨21,0x94d68c65f8632fc12ea213cd804a4182520dd2fe31eb200fc0a07e0501b4f6⟩⟩
theorem good211 : field211.Valid := ⟨by decide +kernel,trivial⟩
def field212 : Field := ⟨4,84542472,8,48,⟨3,0x1c602c688⟩,⟨7,0x3060c003001⟩,.square ⟨21,0x207f31c086a581bac48cf0c1351e64d9d02829a0d0⟩⟩
theorem good212 : field212.Valid := ⟨by decide +kernel,trivial⟩
def field213 : Field := ⟨4,101189632,10,48,⟨4,0x9876543210⟩,⟨7,0x306000000000000060⟩,.square ⟨21,0xd5139c383d204630c00f013e100d50e04f8403543869f5073a2a⟩⟩
theorem good213 : field213.Valid := ⟨by decide +kernel,trivial⟩
def field214 : Field := ⟨4,117966856,9,48,⟨4,0x876543210⟩,⟨7,0x6000000000000060⟩,.square ⟨21,0x13cc994d2640c387461c3ab7c761870eadf1d96f8ec4beb6⟩⟩
theorem good214 : field214.Valid := ⟨by decide +kernel,trivial⟩
def field215 : Field := ⟨4,0,16,48,⟨4,0xfedcba9876543210⟩,⟨7,0xedb0002de0⟩,.square ⟨20,0xbb76112a99e20ba5282412a994f4165282478e57e20ba52824852eb547b15282478e57547b14b0b2⟩⟩
theorem good215 : field215.Valid := ⟨by decide +kernel,trivial⟩
def field216 : Field := ⟨4,16909320,9,48,⟨4,0x8070600543210⟩,⟨7,0xc1800000180060⟩,.square ⟨20,0x8290a7d6b5f0893caacd65d4d8290af089365d4d692de⟩⟩
theorem good216 : field216.Valid := ⟨by decide +kernel,trivial⟩
def field217 : Field := ⟨4,67633152,12,48,⟨4,0xba9876543210⟩,⟨7,0x1830600000060⟩,.square ⟨21,0xa66e8896e444b721e16d0f5cc186a08c3505aaaef46cc28573642b9b26be6c⟩⟩
theorem good217 : field217.Valid := ⟨by decide +kernel,trivial⟩
def field218 : Field := ⟨4,84542472,8,48,⟨3,0x1c602c688⟩,⟨7,0x3060000305f⟩,.square ⟨21,0x1298b8debee481c653cc1595243e87b42cfaed7f44⟩⟩
theorem good218 : field218.Valid := ⟨by decide +kernel,trivial⟩
def field219 : Field := ⟨4,101189632,10,48,⟨4,0x9876543210⟩,⟨7,0x6000000000164060⟩,.square ⟨21,0x1738414f78d098f6892d0402d9c028cf34adaac0cf180dca66562⟩⟩
theorem good219 : field219.Valid := ⟨by decide +kernel,trivial⟩
def field220 : Field := ⟨4,117966856,9,48,⟨4,0x876543210⟩,⟨7,0x6000000000000060⟩,.square ⟨21,0x11d0b920bb914806ca4036bfb4e2900dafed397f69c95d76⟩⟩
theorem good220 : field220.Valid := ⟨by decide +kernel,trivial⟩
def field221 : Field := ⟨4,0,16,48,⟨4,0xfedcba9876543210⟩,⟨7,0x1900000170069260⟩,.square ⟨21,0x7f8c2138d406f92024864189320a1138754708a80e1ac85096dd86d54c8a46c1e5ff22a6c115125040e7⟩⟩
theorem good221 : field221.Valid := ⟨by decide +kernel,trivial⟩
def field222 : Field := ⟨4,16909320,9,48,⟨4,0x8070600543210⟩,⟨7,0x600003060c003000⟩,.square ⟨21,0x76af4724685a4ef60a2868dac03b5785a4ecd1b585a507⟩⟩
theorem good222 : field222.Valid := ⟨by decide +kernel,trivial⟩
def field223 : Field := ⟨4,50531340,7,48,⟨3,0x6005004688⟩,⟨7,0x1830600000041⟩,.square ⟨21,0x617b8cbfaae5fd5735efe188418c420cc0b3e⟩⟩
theorem good223 : field223.Valid := ⟨by decide +kernel,trivial⟩
def field224 : Field := ⟨4,67633152,12,48,⟨4,0xba9876543210⟩,⟨7,0x1830600000060⟩,.square ⟨21,0x95e08ac6705633816336133680607b0303d9d55cd1b8c20ee500772801bfde⟩⟩
theorem good224 : field224.Valid := ⟨by decide +kernel,trivial⟩
def field225 : Field := ⟨4,84542472,8,48,⟨3,0x1c602c688⟩,⟨7,0xc180000c180001⟩,.square ⟨21,0x96216b09fe47d6d8700e60fdd13abab4ed56499d7a⟩⟩
theorem good225 : field225.Valid := ⟨by decide +kernel,trivial⟩
def field226 : Field := ⟨4,101189632,10,48,⟨4,0x9876543210⟩,⟨7,0x306000000000000060⟩,.square ⟨21,0xd34dfc42481d2ef8c0a3c11b6e0dc41046db83710467c2275c53⟩⟩
theorem good226 : field226.Valid := ⟨by decide +kernel,trivial⟩
def field227 : Field := ⟨4,117966856,9,48,⟨4,0x876543210⟩,⟨7,0x6000000000000060⟩,.square ⟨21,0x13de954a31b0c460462302b810c188c0ae04317021850610⟩⟩
theorem good227 : field227.Valid := ⟨by decide +kernel,trivial⟩
def field228 : Field := ⟨4,0,16,48,⟨4,0xfedcba9876543210⟩,⟨7,0x6983060⟩,.square ⟨21,0x8126a2785753c2ba3212881269a785793c2bc32127000000000000000000000⟩⟩
theorem good228 : field228.Valid := ⟨by decide +kernel,trivial⟩
def field229 : Field := ⟨4,16909320,9,48,⟨4,0x8070600543210⟩,⟨7,0x6001800600000060⟩,.square ⟨20,0x773ea7d065f8c267d065f8c26c5bca5e66e5e66e6eaf3⟩⟩
theorem good229 : field229.Valid := ⟨by decide +kernel,trivial⟩
def field230 : Field := ⟨4,50531340,7,48,⟨3,0x6005004688⟩,⟨7,0x1830600000036⟩,.square ⟨21,0x5d783cb7bfe5bdff310ae20de3106f18c1ce8⟩⟩
theorem good230 : field230.Valid := ⟨by decide +kernel,trivial⟩
def field231 : Field := ⟨4,67633152,12,48,⟨4,0xba9876543210⟩,⟨7,0x1830600000060⟩,.square ⟨21,0xdbba093d8449ec219f67099b21a2630d1319a7bcd4c4b28038c401c625fc1e⟩⟩
theorem good231 : field231.Valid := ⟨by decide +kernel,trivial⟩
def field232 : Field := ⟨4,84542472,8,48,⟨3,0x1c602c688⟩,⟨7,0x30600003060⟩,.square ⟨21,0xfbc38bb306628c262e114f7a53ae00c05c56e3024⟩⟩
theorem good232 : field232.Valid := ⟨by decide +kernel,trivial⟩
def field233 : Field := ⟨4,101189632,10,48,⟨4,0x9876543210⟩,⟨7,0x6000000000168060⟩,.square ⟨21,0x157d1550417088c48910c4050dc02c912d44aabeaf19b4ea71408⟩⟩
theorem good233 : field233.Valid := ⟨by decide +kernel,trivial⟩
def field234 : Field := ⟨4,117966856,9,48,⟨4,0x876543210⟩,⟨7,0x6000000000000060⟩,.square ⟨21,0x12f45b1b31b0caf74657babc436195eeaf10d97886cab8f8⟩⟩
theorem good234 : field234.Valid := ⟨by decide +kernel,trivial⟩
def field235 : Field := ⟨4,0,16,48,⟨4,0xfedcba9876543210⟩,⟨7,0x5572ee0⟩,.matrix matrix235⟩
theorem good235 : field235.Valid := ⟨by decide +kernel,pos235⟩
def field236 : Field := ⟨4,16909320,9,48,⟨4,0x8070600543210⟩,⟨7,0xc183060⟩,.matrix matrix236⟩
theorem good236 : field236.Valid := ⟨by decide +kernel,pos236⟩
def field237 : Field := ⟨4,50531340,7,48,⟨3,0x6005004688⟩,⟨7,0x183060000005a⟩,.matrix matrix237⟩
theorem good237 : field237.Valid := ⟨by decide +kernel,pos237⟩
def field238 : Field := ⟨4,67633152,12,48,⟨4,0xba9876543210⟩,⟨7,0x1830600000060⟩,.matrix matrix238⟩
theorem good238 : field238.Valid := ⟨by decide +kernel,pos238⟩
def field239 : Field := ⟨4,84542472,8,48,⟨3,0x1c602c688⟩,⟨7,0xc1800000180060⟩,.matrix matrix239⟩
theorem good239 : field239.Valid := ⟨by decide +kernel,pos239⟩
def shelf200 : Library := (join 220 (join 210 (join 205 (join 202 (join 201 (fun _ => field200) (fun _ => field201)) (join 203 (fun _ => field202) (join 204 (fun _ => field203) (fun _ => field204)))) (join 207 (join 206 (fun _ => field205) (fun _ => field206)) (join 208 (fun _ => field207) (join 209 (fun _ => field208) (fun _ => field209))))) (join 215 (join 212 (join 211 (fun _ => field210) (fun _ => field211)) (join 213 (fun _ => field212) (join 214 (fun _ => field213) (fun _ => field214)))) (join 217 (join 216 (fun _ => field215) (fun _ => field216)) (join 218 (fun _ => field217) (join 219 (fun _ => field218) (fun _ => field219)))))) (join 230 (join 225 (join 222 (join 221 (fun _ => field220) (fun _ => field221)) (join 223 (fun _ => field222) (join 224 (fun _ => field223) (fun _ => field224)))) (join 227 (join 226 (fun _ => field225) (fun _ => field226)) (join 228 (fun _ => field227) (join 229 (fun _ => field228) (fun _ => field229))))) (join 235 (join 232 (join 231 (fun _ => field230) (fun _ => field231)) (join 233 (fun _ => field232) (join 234 (fun _ => field233) (fun _ => field234)))) (join 237 (join 236 (fun _ => field235) (fun _ => field236)) (join 238 (fun _ => field237) (join 239 (fun _ => field238) (fun _ => field239)))))))
theorem shelf200_ok : Good shelf200 := (node 220 (node 210 (node 205 (node 202 (node 201 (leaf good200) (leaf good201)) (node 203 (leaf good202) (node 204 (leaf good203) (leaf good204)))) (node 207 (node 206 (leaf good205) (leaf good206)) (node 208 (leaf good207) (node 209 (leaf good208) (leaf good209))))) (node 215 (node 212 (node 211 (leaf good210) (leaf good211)) (node 213 (leaf good212) (node 214 (leaf good213) (leaf good214)))) (node 217 (node 216 (leaf good215) (leaf good216)) (node 218 (leaf good217) (node 219 (leaf good218) (leaf good219)))))) (node 230 (node 225 (node 222 (node 221 (leaf good220) (leaf good221)) (node 223 (leaf good222) (node 224 (leaf good223) (leaf good224)))) (node 227 (node 226 (leaf good225) (leaf good226)) (node 228 (leaf good227) (node 229 (leaf good228) (leaf good229))))) (node 235 (node 232 (node 231 (leaf good230) (leaf good231)) (node 233 (leaf good232) (node 234 (leaf good233) (leaf good234)))) (node 237 (node 236 (leaf good235) (leaf good236)) (node 238 (leaf good237) (node 239 (leaf good238) (leaf good239)))))))
end L128.Bound23.Bank
#print axioms L128.Bound23.Bank.shelf200_ok
