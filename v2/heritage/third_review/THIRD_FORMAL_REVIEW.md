# Scope of the one-third formalization

This audit compares the Lean source, the recorded objects and two runs of the 66 local modules, including a clean build of the article-specific layer. The 535 imported project modules were reused. The accompanying JSON records both sets of import edges, source and object digests and the literal axiom queries. This is an internal check of the evidence. It does not claim that every external input or the whole graphon theorem has a Lean proof.

## Quantifiers and assumptions

The large-independence branch assumes finite cut approximation and the lower degree bound almost everywhere. At independence at least 2/5 it gives the half bound and the balanced-pentagon equality criterion. The statement about small mean deficit is a reduction. Under cut compactness, finite cut approximation and the discrete local pentagon theorem for even order, counterexamples at arbitrarily small positive deficits would give a kernel at the degree threshold, with independence below 2/5 and minimum cost at least 1/50. The strengthened obstruction also forces zero probability of the specified twelve-site witness.

The positive-copy argument starts from a measurable kernel in the unit interval on a probability space, zero triangle integral, the lower degree bound almost everywhere and positive probability of the prescribed edges in twelve independent draws. Its cost bound is 23/1152. The twelve-vertex census is now discharged by a local proof using kernel reduction. The resulting structural split assumes a symmetric irreflexive, maximal triangle-free relation and an exactly covering list of 3m positions, with 1 ≤ m ≤ 4. Every vertex must see exactly m positions, counted with multiplicity. It yields three-colourability, the Chvátal witness or a hexagonal structure. The existence of such a list is a separate issue.

For the finite hexagonal configuration the loss bound is twice the missed mass at most the hub mass. Two active opposite pairs yield cost at most 23/1152 by direct selection, independent of the equality analysis for the loss estimate. For one active pair the proof gives loss at most 7/150 or strict cheapness. The endpoint reduction assumes a finite maximal triangle-free graph, positive probability weights, degrees at least 1/3 and minimum cost at least 1/50. It leaves the four-occurrence property, three-colourability or a single active pair with strictly positive loss at most 7/150. These alternatives are not a contradiction.

The strict weighted Vega result allows the specified two optional deletions and requires positive mass on every other site, normalization and degree at least 1/3 at sites of positive mass. Its sole bibliographic premise in the formal interface is the ordinary even-order blow-up assertion for all Andrásfai cores. The cloning and real-weight transfer are part of the proof. The bordered-core extension takes explicit scalar tests. The large-block exclusions and circle budget are scalar implications. Their input inequalities must come from the geometric construction.

The maximal extension, passage to a countable sample, circular limit and identification of the remaining small-loss case with a bordered core still use the written argument. In particular neither of the two main theorems is declared formalized in full.

## Trust boundary

The axiom queries on the fourteen interfaces use only standard Lean foundations. Some older imported files contain separately named theorems checked using compiled Boolean evaluation. The transitive axiom lists here show that those compiled reductions are not used in the fourteen interfaces. The distinction between an imported file and the actual dependencies of a theorem matters. Type parameters encoding external mathematical inputs are still present even when no extra axiom appears.

## Literal axiom records

These 14 statements belong to an import graph of 66 local modules and 535 older project modules. The latter include 16 files with at least one separate compiled declaration. The two builds agree byte for byte on every local object. The local logs contain 296 distinct names with axiom queries. Their count includes auxiliary results.

~~~text
'SparseHalfSuite.Graphon.Third.large_independence_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SparseHalfSuite.Graphon.Third.deficit_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'SparseHalfSuite.Graphon.Third.reduced_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'SparseHalfSuite.Graphon.Third.chvatal_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'SparseHalfSuite.Graphon.Third.Census.classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'SparseHalfSuite.Graphon.Third.structural_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'SparseHalfSuite.Graphon.Third.Six.Ground.loss' depends on axioms: [propext, Classical.choice, Quot.sound]
'SparseHalfSuite.Graphon.Third.Six.Ground.two_active' depends on axioms: [propext, Classical.choice, Quot.sound]
'SparseHalfSuite.Graphon.Third.Six.Ground.single_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SparseHalfSuite.Graphon.Third.Six.endpoint_reduced' depends on axioms: [propext, Classical.choice, Quot.sound]
'SparseHalfSuite.Graphon.Third.Border.Setup.extend' depends on axioms: [propext, Classical.choice, Quot.sound]
'SparseHalfSuite.Graphon.Third.Crown.weighted_vega' depends on axioms: [propext, Classical.choice, Quot.sound]
'SparseHalfSuite.Graphon.Third.Rim.exclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'SparseHalfSuite.Graphon.Third.Rim.circle_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

| Module | SHA-256 of source | SHA-256 of object |
|---|---|---|
| ThirdBernstein | 923e5c1471458f4a8c64343c3b285f668cc84f53dad721608ce2a91d4059c078 | b957db2e3aef1f433efc2f9b71ce94b742886285375b46e8c920288c066fbf7b |
| ThirdBlocks | 79faa484214040532b526a5664db8b7f38f4a84e6dd9fb0e085b39894ea16649 | 6fcd850136e17034fc62160482be2d11ee4dbcc44a04cb36853c8f1def00c3ab |
| ThirdBorderDegrees | 32e6b6345c9bb3d3b79452aeb1a6ecbf3611f3bf9e641fbff38c5342bf0517f6 | 474437375e3bdbf64bc52869b75724c5707a65a1838492344607354f7771f2dd |
| ThirdBorderPrice | 803d5e569d80d40a90f28e839f313b90035afae89702b8b6f763a49b3eadb423 | 5674538d90564af864947aa2f7b4b1f64e0a1b4d9804a19fb8c06763c21cb7a9 |
| ThirdBorderProfile | 75c9471ce14d1f03d167824585204f6229a5af84d263c33f951b13c8714b00f5 | fe63a1e377a8122982ca48fd4cb4a201226f50320687c81fba6a07b2d617bbfe |
| ThirdBorderSelect | 7cfa8930881d66ea232ce01d16d803787a1843f92ec5a6d6b24b0568999a88f0 | 270b1a4c98e11f020e2576b6f6d6f9fc24e3725fd4998fb3496b8454cfb1d414 |
| ThirdBorderSmall | 886e68ba6a74ac0ec2e6097b77155bfe85fd0d235ede5e4242c1faf1f8ae97cd | 9631f3c03cf4003eb7b8222dbad19c054d59e16e1a8e4bf720b30a7813293a3a |
| ThirdBranch00 | 24c30b5a1c76479aa7ad34ed8566d2a55c6277f5801e8ac310a5d01ff96dc3c0 | 593cb65c619c0a6393926abd858710e2804bc71f65ef3339df52e84fe92b7b5b |
| ThirdBranch01 | 36be572752953cedd447c08be38718a28d2bc4b25e16f397778c777fd8dedc72 | 462d723343395e8d8bad585099692aebb769f7ba7a59c47870afe3cc47f4881d |
| ThirdBranch02 | d52505e35e0027e3ca005ed7b1fd56ad43103ffcc4ad2d5d4db8d4324ff1f2d3 | cc0b720e7d1fb3d16a8861f14ab52785d0fb930e43db6066de2c8060fefc4679 |
| ThirdBranch03 | a9f521e1e886d83485fdcd970ba0e3bd319b21470a6f647d36c6b34db8308c05 | 91e25a485d4996e9f062fba6dcac79bf3e0d5a86645e25bd1b22a4ac1b90908a |
| ThirdBranch04 | f4d5ab1cdb3e97bed57a04341be78f8bbba3786c53587c5ed95abdd1a1512a35 | 89da64cdc6052524adfb1bcebac6bf61ad80a7bfdcfa5a56ee9b8af4a613e457 |
| ThirdBranch05 | dc9620cc7bf8e94aa639fad13e540525f872ac2a747b4160b2941651a6f7696e | a1ca0dac893fa71284e7f49577893f08ef40831ee943535eed6a58ad14d69ca2 |
| ThirdBranch06 | 991a2a37ba29c20bb8ed2dccf2fba2891df602e5a60d1a82a472aac246f32dfc | fe78676b5cf00f3735d3198fb94b73ba78523c9fc5c7462ffbcc3651a5c41921 |
| ThirdBranch07 | 659909663877fafdbe404cba23b26540bb4e49026a9cf003569de4197c9a9d4a | 3fb428bb361067492d885b897f264ac276fbb058f2e9594c960e65822283b1f3 |
| ThirdBranch08 | 394eaec2846bd84b08e9922d462b16460b4390d32f60a53c0d381eda5e968869 | 498a91c890b394be48b296af7925c90c8fbaddb05830626f9513de354a192fa6 |
| ThirdCatalogue | f79ed23ec2a778c9855b7c9861d446201425a93fbebaa22c9fb930736d956ae3 | 0fe2bdce4a0efcbcbf1dc5c3c51a9f334463bec65cc3504e31767e595c485ff2 |
| ThirdCensus | 4a9aeca358d1ec77607abefb1040b05109080bde9945562862df1ec2558df443 | 6e65e2c494f9f2cf1a8eaf4b6a7803f7ffba2aeb28f988effce123bc588ebf6e |
| ThirdChvatal | 1c812186334e943d4369ef29498ef3fd298f7995f1e04086d61e910dd9865899 | 95203edb885d9aac3b2226cf3e3c558202aa56373a83a8faafda5277f8baf797 |
| ThirdChvatalPositive | 7516417debe3e205b6436f93e1dfdd2175731338c38b622174aff29921703a86 | 9fb1befba1a70d0f156eff561ee2555ffb5fc8a7c50aedc824e7be3369684ead |
| ThirdColourKernel | 8c4c406fc991a4b4ad556035de1c8f104412c969248211fdaffcb0d0afd57a65 | a9cb8962ce0b648132a0f402a352c86a11004084d3dc4d80bd89f141ef5848bc |
| ThirdCopies | 4397244bcab520ca4e135f599c83c1cafb9e187dc1a7c35f07804481878a7c5b | d321aaebb32f3d7d1f56f4e6bca3716be52a207ddc62e38182f150b23f622d71 |
| ThirdDeficit | 553ca2db24d6a13694783908dffcfb0fad049e1092796def2903ad9e36e665cb | 503a73b905f0f7fbaf231baf3e4b131a9696a318ddfcf47c82381d95de8fb32c |
| ThirdEquality | 7c8e4164a6ab91828792017533cf28decd46199b404d5868bdf4e2219c74449b | 48b876912b3ffff8de7b9181d63050e1784afca1258a39e045575a95b5c23097 |
| ThirdFour | 0738576f832a0c1827e99b7e93bec7eb5713f838fa0121e67989478fd3c42133 | af446d53d1f725ce0a8b0eb56e2829ff1628576d8d619a787421b29317f16857 |
| ThirdHead | 4e6d469c62d9b360d4551683735d67c31179354b3322cf55c4e3c916fa5d5c50 | c5626a537f444351c2f76ca366415cb112c08c81eb8dfcb554054ade2dc7eb52 |
| ThirdHexBuyer | 8d75bf4b8ebc377f4de8d7b7204ff942e7e742ea02475599df1ca5b065544bc5 | 1907d32abaf3431c50e0fd757af7b44d0cf855ddebb80401be80acb8270e5ed3 |
| ThirdHexEnd | 211b25768815f062349f83355d38f6947476b1613a2a7f874388d35362b89b1b | 0cf707668e7e5b42b63cff78b0d9ce3482e6e5cd6374f0cb3ea68fad3f3ed3d0 |
| ThirdHexFields | 1c4fbecf8cf6c4f53c95cd1af1ba0efe374cab34e68a4aa9ce0fa92b5537491a | 68d29c0c99ca101823ab888b6844627c94d1b79d48a49b0c56d076bd2b8e720e |
| ThirdHexFloor | c733791f84aa7899f2b20b3ac3f4b416d1dfeec0c90bef41c2cee33d20e7defb | 252046c405bc59ab6cb804706f90f3a11baf19406b4d85e5d1603560392553d0 |
| ThirdHexLoss | 3d065950d29c682b063b71ad786db1c4ac2d7f13b944ebe04ce739b84e45b207 | 938d4bb89e4e0aad07c4db8fee54d2be6132f0e4e7fd10d8c587b42f26b1f665 |
| ThirdHexReceipt | 4f59e59aa5b01e24a1695ad570ba7a025bb6d76e9bc793721b3888a4b41315c2 | 76a25a49c0b0c3faa4f9a6a5d38d86156f5bd977bcbe2ed1c7f30946458de796 |
| ThirdHexSingle | e06634041ea4829986fb37c06ed963e95fa1e8976ab2943593ac64e97b91252d | ee9b582951bfbddd1284f279b52dcf607297d70182fd69b983aaeb5c266c799d |
| ThirdHexSpine | 6508113372a15a9a44642ef175bc760700ef22f71361ba1ae4e4d222d55b6590 | a87bcef58b5a340427474ee0a668ca513ce2bc2f7178686e5dc7bf0b62f5ac15 |
| ThirdHexTable | 78bd373f15470d418c83d6737e79c99f67caff4c435173e0d6e0c55eeba6af58 | 7435fe01f1a6b7267e740596ac54247bf6af265eee66f1348e94630a8fb1380d |
| ThirdHexTwo | 676c7d8b1f828e2d9b66a48c282d428d263b4eebf45d3c7b4478dd5ce9909de4 | c1ea248472c8c0e25b9e00289f59e7c0536d9e2bdf655ff2bde5212a4662ca4e |
| ThirdHexagon | 0e327ec6e592d240baf3ca353e805deaae7ec8036b37019d93c71eaa63e87952 | cb0149bae3c58a367a02761ba6f88eec6e1271617c71083b25e9b479e3a68a9b |
| ThirdHom | 4aefcd59a3317f91eea581d25e22c53d151afe5dc7db5c4ed0dd1ea38a792c1a | d78dee57cc179b4ae9d0aadda2e230f5cccf98f00e468ede5936ea0bf2fa87fb |
| ThirdLedger | 1aa84cc5aa1fd7034cf31f1850b7b524f879304fe13fbb7bc44455c95672c046 | 8c6b1426f39050cc7db848ce8b13d0acc9d4feb3469f0e045f312c3db7844201 |
| ThirdLimits | 818836c0ec2f055282511c4c7cb15db6b05a1adc8a9c1bcd2c1662fbc4b17ac6 | 6d779d4af8bfd1a982b3d55f607c04e9225a55687b8c601579e83cb31bc931b2 |
| ThirdObstruction | 308e6070243fe0fefd8d16932b84d06124154f45658d5c0952a1c1e1692bd6c7 | c07ac267ecbe7d991357b68a6ba0b2203fe010593cfc5abfe106fe9034bc6d16 |
| ThirdPacking | e563abb1a8ad88104d99d28dba54d7f9b01dbd35961513b1f25a66c027d18e9a | d4bcec8ce49c99ad4f50b05411d00403d3debddcb75db238a21ef0b75667a16a |
| ThirdPalettes | d1dac990bee0fd5f557c827283a5c079043b47d8abcd71888e2acf04e0c35238 | b3f841db81ba0132c93ff6936583b2d2503e97e64474febe13c42d70ecf32fda |
| ThirdPermutation | 37bbae95f6e212c710bb0f69cd0f7869396fe95d8c07267aa8460e4c38c98675 | c03fbc82502f8197e29b8b0d2377f4ceee065ef488035bc9b4eb4364b489d2ec |
| ThirdReduction | 79ffa5b693f8132fec5b8acb2affddd74cabb1fc33362febd8f6bc6399b1589b | 2cdbb39edb8710444046f1478e122c32955896b6980cd69319df291088c005e8 |
| ThirdRep | 73e4021d3673e1b0a1cd745cffcca1aecdb7f957c9790a87823024d1156eb178 | 5f4ab654e4ed1ffa64e7b4dd962201fb5c5f7be484b9549503120a2881f84e7a |
| ThirdSampling | 4ff65d7a5bb1070ed8a56642c7c14d8f3ffeb389dd2f6369040f8dd2b1ab8fa2 | 0321db5e3d110faab4379be731fde59c69a6bb087f2e4f45c8bfbb2c185953dd |
| ThirdSaturation | dd43c39c37815c3a91703d734aa527926154bebc190bf57a30a629fd0b545d8f | 5a35e805fb89f8ae2a88ca5aaca4ec7761542a2cf50a707851eca65613682090 |
| ThirdSecond | 39d8f6a889b524bffa51168ce10b35abf88517596d8ce96f50314ce13652eba2 | 974579906ace46bc0918cb700c27ae1a1fd1ef0a9196c8a6321d7cf867f61e0b |
| ThirdSignatures | 0be21280ece18a27ba35d2802389f4031215d3ebde73ce110c84b943339efab5 | 36fc3cea12fc96533291bfeca3494b30190e7ff9d69d8151c02e54155a1ef72b |
| ThirdTraces | 80122d4ba83b5e5ce5ffa944e9a796465f02e0dada8b65cba2ed4cadfc1da586 | ed0b255420a02b071375daae54f6355a1da79105f0ed84ace8259829c5f003ea |
| ThirdValidate | 90cdb5375d31c6a648886b7117e8515abc4cb3046abca474944174f0f384e25f | 71809b0ce9f0f1da099f792a6a55c3d7bd67f185c26e180b1e8b7cd4395a776b |
| ThirdVega | baa210dcb7652c60c01c1b7753190efe51a57196d4c5fa020610e6ec696b8c85 | 92e9a8bb32155d29d1ea25b1b0ee6676f607e1dae8e8feac16736ea852c3dbbf |
| ThirdVegaBase | f12aef0f5fadf1230bf3d0a951996b1d5a88e35f2de9376076ddfb26e50e3c2d | 468951d5381005753af1fcd454e74c073f7d9fa5a962ffdec1f47572af0fb104 |
| ThirdVegaIndex | 4f3f07c9a0f98eefc2b4d349ac99a5ff45a31e6ad6b48a4bc08dd2307327c182 | d21fbbc4439a6e84b59104d1a452c127998b6ed71ccf98daecd6a3981f1c711d |
| ThirdVegaLarge | 73245a10ecf01524bcc61cc714bb79a9f61d2e56ebbcb255ca5b507b26f0c3af | d31526344c159418250b956adddebf5a63e316e2b87b4c0bf6acc2a7faaaf945 |
| ThirdVegaOmissions | 53ce50dfe7084496bac5238eea8b7052bccec79e65658d4c8411e0e8d9933c3d | 3383862c7d5032988068dfb86f7aea9f8327229840f004e2c634e4af7e23a79d |
| ThirdVegaPentagon | 8b3235ac70543a32d79f61520f1cd836df862c5a014986437fa87ec8e9ca15a0 | e2163592e3b1ea7d97c009a79022ecfb558ef1a0c90e95f420a04fea2c99cd42 |
| ThirdVegaPerm | 54e48011f3b2369a6870e042a1404df73b51cfbb96fde2ac6897f0ad58fd6757 | 891f4af3146ce85ed29e943a6155485b65b17ac7e6ab1478f71c57a0cbcdde63 |
| ThirdVegaPivot | 5f194bd86b174ee7b42d86e6706b8feae52be9468215ff661b01ed3de4553ca7 | 414756c200c1ddfa598fe86af1c5f0e3ecff1abaf8828ed5970d0be0fedb847c |
| ThirdVegaRelabel | c5d628f442540622d060d608abb658fbfd9166d7299ae3a9940f88a328b4cdd6 | 9bf9734427fdd850200a2c9eafe9e8172197d0fbcbeb48e058bd138dcb23e11a |
| ThirdVegaSetup | 3e2feac2d89d45a4b14247d99c6ddf9ce94a84b3d5c30f27affd35527a2282ff | 739c3410383817d4579d188a7875cdbef176c358004040d61783456496d79bf5 |
| ThirdVegaSpokes | b881afb03bd9b8167f5f20a408945e07a02275bdc13652fc3d71660828ceb42f | 90871dd0472cb1ab8f9ffafe9a614c9c1aa882f1c27358304d4f462f2dfd7936 |
| ThirdVegaTriples | 4a523f6b7dbed37dff9a5921194a23ac2e5f5c7fc2d0113d9f264b9d55ddd112 | f4b9661507e02b433685a108ff25b8eb3dcd703a4a4e7b1a6bcab736d33ddde7 |
| ThirdVegaTwelve | 52a44d4522bde511ddb3933880be7fdd3535b3b76ffae4c64d309162cfc04342 | 0cd4afac4c385d1da5b47423e63b75387516ca696481e8733bb7316d11b02a7f |
| ThirdWalk | 616cebcf8f660e514f0f9ddf43da23d508715a7c32830e3f35065f8f15633cae | 0fa8c129c7d472566070399a0c270640e945d694b5e7e85646b7298345dbf31f |
