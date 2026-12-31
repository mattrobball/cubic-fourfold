module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_comparison
import HodgeAtoms.Nodes.Concepts.cotangent_tower_row.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.third_pushout
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.SqZeroExt
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeSequence
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_cotangent_cochain_complex_public.augmentedModule.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation_steps.generators
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.differentials.api

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open PresheafCotangent
universe u
set_option backward.isDefEq.respectTransparency false

private instance ringCatSheaf_locallyInjective_id
    {E : Type u} [SmallCategory E] {J : GrothendieckTopology E}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    (R : Sheaf J CommRingCat.{u}) :
    CategoryTheory.Presheaf.IsLocallyInjective J (𝟙 (ringCatSheaf R).obj) :=
  CategoryTheory.Presheaf.isLocallyInjective_of_injective J
    (𝟙 (ringCatSheaf R).obj) (fun _ _ _ h => h)

private instance ringCatSheaf_locallySurjective_id
    {E : Type u} [SmallCategory E] {J : GrothendieckTopology E}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    (R : Sheaf J CommRingCat.{u}) :
    CategoryTheory.Presheaf.IsLocallySurjective J (𝟙 (ringCatSheaf R).obj) :=
  CategoryTheory.Presheaf.isLocallySurjective_of_surjective J
    (𝟙 (ringCatSheaf R).obj) (fun _ x => ⟨x, rfl⟩)

private noncomputable def derivationEquiv
    {C : Type u} [SmallCategory C]
    {A B : Cᵒᵖ ⥤ CommRingCat.{u}} {φ : A ⟶ B}
    (P : Over (Under.mk φ)) (M : PresheafOfModulesOfCommRing.{u} B) :
    (PresheafCotangent.augmentedModule P ⟶ M) ≃
      PresheafOfModulesOfCommRing.Derivation'
        ((PresheafOfModules.pushforward.{u} (F := 𝟭 C)
          (R := B ⋙ forget₂ CommRingCat RingCat.{u})
          (Functor.whiskerRight P.hom.right
            (forget₂ CommRingCat RingCat))).obj M) P.left.hom :=
  let adj := PresheafOfModules.pullbackPushforwardAdjunction.{u} (F := 𝟭 C)
    (R := B ⋙ forget₂ CommRingCat RingCat.{u})
    (S := P.left.right ⋙ forget₂ CommRingCat RingCat.{u})
    (Functor.whiskerRight P.hom.right (forget₂ CommRingCat RingCat))
  (adj.homEquiv _ M).trans
    ((PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal'
      P.left.hom).homEquiv _)

private theorem derivationEquiv_d
    {C : Type u} [SmallCategory C]
    {A B : Cᵒᵖ ⥤ CommRingCat.{u}} {φ : A ⟶ B}
    (P : Over (Under.mk φ)) (M : PresheafOfModulesOfCommRing.{u} B)
    (f : PresheafCotangent.augmentedModule P ⟶ M) (V : Cᵒᵖ)
    (x : P.left.right.obj V) :
    (derivationEquiv P M f).d x = f.app V (generator P V x) := by
  rw [derivationEquiv, Equiv.trans_apply,
    PresheafOfModulesOfCommRing.Derivation.Universal.homEquiv_apply,
    Adjunction.homEquiv_unit]
  rfl

/-- A relative derivation on an algebra maps to the square-zero extension by its
augmentation and its derivative. -/
private noncomputable def derivationToSqZero
    {C : Type u} [SmallCategory C]
    {Sbase T R : Cᵒᵖ ⥤ CommRingCat.{u}}
    {M : PresheafOfModulesOfCommRing.{u} R}
    (g : T ⟶ R) {ψ : Sbase ⟶ T}
    (D : PresheafOfModulesOfCommRing.Derivation'
      ((PresheafOfModules.pushforward.{u} (F := 𝟭 C)
        (R := R ⋙ forget₂ CommRingCat RingCat.{u})
        (Functor.whiskerRight g (forget₂ CommRingCat RingCat))).obj M) ψ) :
    T ⟶ Stacks.PresheafOfModules.sqZeroExtPresheaf M := by
  let N := (PresheafOfModules.pushforward.{u} (F := 𝟭 C)
    (R := R ⋙ forget₂ CommRingCat RingCat.{u})
    (Functor.whiskerRight g (forget₂ CommRingCat RingCat))).obj M
  have hsmul : ∀ (U : Cᵒᵖ) (a : T.obj U) (m : N.obj U),
      a • m = (g.app U).hom a • (show M.obj U from m) := by
    intro U a m
    change a • m = (g.app U).hom a • (show M.obj U from (show N.obj U from m))
    rw [ModuleCat.restrictScalars.smul_def]
    rfl
  have hmul : ∀ (U : Cᵒᵖ) (a b : T.obj U),
      (show M.obj U from D.d (X := U) (a * b)) =
        (g.app U).hom a • (show M.obj U from D.d (X := U) b) +
          (g.app U).hom b • (show M.obj U from D.d (X := U) a) := by
    intro U a b
    have h := D.d_mul (X := U) a b
    rw [← hsmul U a (D.d (X := U) b), ← hsmul U b (D.d (X := U) a)]
    exact congrArg (fun z : N.obj U => show M.obj U from z) h
  refine {
    app := fun U =>
      Stacks.PresheafOfModules.sqZeroExtLift M (g.app U) (D.d (X := U)) (hmul U)
    naturality := ?_ }
  intro U V i
  refine CommRingCat.hom_ext (RingHom.ext fun x => Stacks.PresheafOfModules.sqZeroExt_ext ?_ ?_)
  · change Stacks.PresheafOfModules.sqZeroExtFst
        ((Stacks.PresheafOfModules.sqZeroExtLift M (g.app V) (D.d (X := V)) (hmul V)).hom
          ((T.map i).hom x)) =
      Stacks.PresheafOfModules.sqZeroExtFst
        ((Stacks.PresheafOfModules.sqZeroExtMap M i).hom
          ((Stacks.PresheafOfModules.sqZeroExtLift M (g.app U) (D.d (X := U)) (hmul U)).hom x))
    rw [Stacks.PresheafOfModules.sqZeroExtFst_lift,
      Stacks.PresheafOfModules.sqZeroExtFst_map, Stacks.PresheafOfModules.sqZeroExtFst_lift]
    exact congrArg (fun m : T.obj U ⟶ R.obj V => m.hom x) (g.naturality i)
  · change Stacks.PresheafOfModules.sqZeroExtSnd
        ((Stacks.PresheafOfModules.sqZeroExtLift M (g.app V) (D.d (X := V)) (hmul V)).hom
          ((T.map i).hom x)) =
      Stacks.PresheafOfModules.sqZeroExtSnd
        ((Stacks.PresheafOfModules.sqZeroExtMap M i).hom
          ((Stacks.PresheafOfModules.sqZeroExtLift M (g.app U) (D.d (X := U)) (hmul U)).hom x))
    rw [Stacks.PresheafOfModules.sqZeroExtSnd_lift,
      Stacks.PresheafOfModules.sqZeroExtSnd_map, Stacks.PresheafOfModules.sqZeroExtSnd_lift]
    change (D.d (X := V) ((T.map i).hom x) : M.obj V) =
      M.map i (D.d (X := U) x)
    exact D.d_map i x

private theorem derivationToSqZero_snd
    {C : Type u} [SmallCategory C]
    {Sbase T R : Cᵒᵖ ⥤ CommRingCat.{u}}
    {M : PresheafOfModulesOfCommRing.{u} R}
    (g : T ⟶ R) {ψ : Sbase ⟶ T}
    (D : PresheafOfModulesOfCommRing.Derivation'
      ((PresheafOfModules.pushforward.{u} (F := 𝟭 C)
        (R := R ⋙ forget₂ CommRingCat RingCat.{u})
        (Functor.whiskerRight g (forget₂ CommRingCat RingCat))).obj M) ψ)
    (U : Cᵒᵖ) (x : T.obj U) :
    Stacks.PresheafOfModules.sqZeroExtSnd (M := M) (U := U)
      ((derivationToSqZero g D).app U x) = (D.d (X := U) x : M.obj U) := by
  rfl

private theorem derivationToSqZero_fst
    {C : Type u} [SmallCategory C]
    {Sbase T R : Cᵒᵖ ⥤ CommRingCat.{u}}
    {M : PresheafOfModulesOfCommRing.{u} R}
    (g : T ⟶ R) {ψ : Sbase ⟶ T}
    (D : PresheafOfModulesOfCommRing.Derivation'
      ((PresheafOfModules.pushforward.{u} (F := 𝟭 C)
        (R := R ⋙ forget₂ CommRingCat RingCat.{u})
        (Functor.whiskerRight g (forget₂ CommRingCat RingCat))).obj M) ψ)
    (U : Cᵒᵖ) (x : T.obj U) :
    Stacks.PresheafOfModules.sqZeroExtFst (M := M) (U := U)
      ((derivationToSqZero g D).app U x) = (g.app U).hom x := by
  rfl

/-- A morphism into the square-zero extension over an augmentation gives a
relative derivation on its source. -/
private noncomputable def sqZeroMapToDerivation
    {C : Type u} [SmallCategory C]
    {Sbase T R : Cᵒᵖ ⥤ CommRingCat.{u}}
    {M : PresheafOfModulesOfCommRing.{u} R}
    (g : T ⟶ R) (base : Sbase ⟶ T)
    (desc : T ⟶ Stacks.PresheafOfModules.sqZeroExtPresheaf M)
    (hdesc : desc ≫ Stacks.PresheafOfModules.sqZeroExtProj M = g)
    (hvan : ∀ (U : Cᵒᵖ) (a : Sbase.obj U),
      Stacks.PresheafOfModules.sqZeroExtSnd (M := M) (U := U)
        ((desc.app U).hom (base.app U a)) = 0) :
    PresheafOfModulesOfCommRing.Derivation'
      ((PresheafOfModules.pushforward.{u} (F := 𝟭 C)
        (R := R ⋙ forget₂ CommRingCat RingCat.{u})
        (Functor.whiskerRight g (forget₂ CommRingCat RingCat))).obj M) base := by
  have hfst : ∀ (U : Cᵒᵖ) (a : T.obj U),
      Stacks.PresheafOfModules.sqZeroExtFst (M := M) (U := U) ((desc.app U).hom a) =
        (g.app U).hom a := by
    intro U a
    have h := congrArg (fun m : T ⟶ R => m.app U a) hdesc
    simpa [Stacks.PresheafOfModules.sqZeroExtProj_app_apply] using h
  refine {
    d := fun {U} => AddMonoidHom.mk'
      (fun a : T.obj U =>
        Stacks.PresheafOfModules.sqZeroExtSnd (M := M) (U := U) ((desc.app U).hom a))
      (fun a b => by
        change Stacks.PresheafOfModules.sqZeroExtSnd (M := M) (U := U)
            ((desc.app U).hom (a + b)) = _
        rw [map_add, Stacks.PresheafOfModules.sqZeroExtSnd_add])
    d_mul := ?_
    d_map := ?_
    d_app := ?_ }
  · intro U a b
    change Stacks.PresheafOfModules.sqZeroExtSnd (M := M) (U := U)
        ((desc.app U).hom (a * b)) =
      (g.app U).hom a • Stacks.PresheafOfModules.sqZeroExtSnd (M := M) (U := U) ((desc.app U).hom b) +
        (g.app U).hom b • Stacks.PresheafOfModules.sqZeroExtSnd (M := M) (U := U) ((desc.app U).hom a)
    rw [map_mul, Stacks.PresheafOfModules.sqZeroExtSnd_mul, hfst U a, hfst U b]
  · intro U V i y
    change Stacks.PresheafOfModules.sqZeroExtSnd (M := M) (U := V)
        ((desc.app V).hom ((T.map i).hom y)) =
      M.map i (Stacks.PresheafOfModules.sqZeroExtSnd (M := M) (U := U) ((desc.app U).hom y))
    have hnat := congrArg
      (fun m : T.obj U ⟶ Stacks.PresheafOfModules.sqZeroExtObj M V => m.hom y)
      (desc.naturality i)
    change (desc.app V).hom ((T.map i).hom y) =
      ((Stacks.PresheafOfModules.sqZeroExtPresheaf M).map i).hom ((desc.app U).hom y) at hnat
    rw [hnat]
    change Stacks.PresheafOfModules.sqZeroExtSnd (M := M) (U := V)
        ((Stacks.PresheafOfModules.sqZeroExtMap M i).hom ((desc.app U).hom y)) = _
    rw [Stacks.PresheafOfModules.sqZeroExtSnd_map]
    rfl
  · intro U a
    exact hvan U a

private noncomputable def evalTowerCochainIso
    {E : Type u} [SmallCategory E] {J : GrothendieckTopology E}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) (n : ℕ) :
    towerCochainFunctor R ⋙
        HomologicalComplex.eval (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ)
          (-(n : ℤ)) ≅
      (evaluation SimplexCategoryᵒᵖ (PresheafOfModulesOfCommRing.{u} R.obj)).obj
          (op (SimplexCategory.mk n)) ⋙
        PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj) := by
  let C := SheafOfModules.{u} (ringCatSheaf R)
  let Fsh := PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)
  let G : SimplicialObject (PresheafOfModulesOfCommRing.{u} R.obj) ⥤
      SimplicialObject (SheafOfModules.{u} (ringCatSheaf R)) :=
    (Functor.whiskeringRight _ _ _).obj Fsh
  let AFC := AlgebraicTopology.alternatingFaceMapComplex C
  let Ext := ComplexShape.embeddingDownNat.extendFunctor C
  let hExt := ComplexShape.embeddingDownNat.extendFunctorCompEvalIso C
    (ComplexShape.embeddingDownNat_f n)
  let e : towerCochainFunctor R ⋙
        HomologicalComplex.eval C (ComplexShape.up ℤ) (-(n : ℤ)) ≅
      G ⋙ (AFC ⋙ HomologicalComplex.eval C (ComplexShape.down ℕ) n) :=
    Functor.associator G (AFC ⋙ Ext)
        (HomologicalComplex.eval C (ComplexShape.up ℤ) (-(n : ℤ))) ≪≫
      Functor.isoWhiskerLeft G
        (Functor.associator AFC Ext
            (HomologicalComplex.eval C (ComplexShape.up ℤ) (-(n : ℤ))) ≪≫
          Functor.isoWhiskerLeft AFC hExt)
  exact e ≪≫ NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

/-- On a degreewise pushout, the derivative of a map killing the intermediate
coefficients extends uniquely to the pushout. -/
private theorem towerThirdLiftQ_kill
    {E : Type u} [SmallCategory E]
    {A P R : Eᵒᵖ ⥤ CommRingCat.{u}}
    (a : A ⟶ P) (b : P ⟶ R) (n : SimplexCategoryᵒᵖ)
    {M : PresheafOfModulesOfCommRing.{u} R}
    {g' : PresheafCotangent.augmentedModule
      ((towerRightAug a b).obj ((towerStages a b).obj n)) ⟶ M}
    (hg' : (towerDifferentialsMap a b).app n ≫ g' = 0)
    (U : Eᵒᵖ)
    (x : ((towerLeftAug a b).obj ((towerStages a b).obj n)).left.right.obj U) :
    (derivationEquiv ((towerRightAug a b).obj ((towerStages a b).obj n)) M g').d
      (((towerAugMap a b).app ((towerStages a b).obj n)).left.right.app U x) = 0 := by
  let S := (towerStages a b).obj n
  let Pstage := (towerLeftAug a b).obj S
  let Qstage := (towerRightAug a b).obj S
  let kOver : Pstage ⟶ Qstage := (towerAugMap a b).app S
  have hαgen : ((towerDifferentialsMap a b).app n).app U
      (generator Pstage U x) = generator Qstage U (kOver.left.right.app U x) := by
    change (augmentedModuleMap kOver).app U (generator Pstage U x) =
      generator Qstage U (kOver.left.right.app U x)
    exact augmentedModuleMap_generator kOver U x
  have h := congrArg
    (fun m : PresheafCotangent.augmentedModule Pstage ⟶ M =>
      m.app U (generator Pstage U x)) hg'
  change g'.app U (((towerDifferentialsMap a b).app n).app U
    (generator Pstage U x)) = 0 at h
  rw [hαgen] at h
  change g'.app U (generator Qstage U (kOver.left.right.app U x)) = 0 at h
  exact (derivationEquiv_d Qstage M g' U (kOver.left.right.app U x)).trans h

private noncomputable def towerThirdLiftQ
    {E : Type u} [SmallCategory E]
    {A P R : Eᵒᵖ ⥤ CommRingCat.{u}}
    (a : A ⟶ P) (b : P ⟶ R) (n : SimplexCategoryᵒᵖ)
    (M : PresheafOfModulesOfCommRing.{u} R)
    (g' : PresheafCotangent.augmentedModule
      ((towerRightAug a b).obj ((towerStages a b).obj n)) ⟶ M)
    (_hg' : (towerDifferentialsMap a b).app n ≫ g' = 0) :
    ((towerRightAug a b).obj ((towerStages a b).obj n)).left.right ⟶
      Stacks.PresheafOfModules.sqZeroExtPresheaf M :=
  derivationToSqZero ((towerRightAug a b).obj ((towerStages a b).obj n)).hom.right
    (derivationEquiv ((towerRightAug a b).obj ((towerStages a b).obj n)) M g')

private theorem towerThirdLiftQ_snd
    {E : Type u} [SmallCategory E]
    {A P R : Eᵒᵖ ⥤ CommRingCat.{u}}
    (a : A ⟶ P) (b : P ⟶ R) (n : SimplexCategoryᵒᵖ)
    {M : PresheafOfModulesOfCommRing.{u} R}
    {g' : PresheafCotangent.augmentedModule
      ((towerRightAug a b).obj ((towerStages a b).obj n)) ⟶ M}
    {hg' : (towerDifferentialsMap a b).app n ≫ g' = 0}
    (U : Eᵒᵖ)
    (x : ((towerRightAug a b).obj ((towerStages a b).obj n)).left.right.obj U) :
    Stacks.PresheafOfModules.sqZeroExtSnd (M := M) (U := U)
      ((towerThirdLiftQ a b n M g' hg').app U x) =
        (derivationEquiv ((towerRightAug a b).obj ((towerStages a b).obj n)) M g').d x := by
  change Stacks.PresheafOfModules.sqZeroExtSnd (M := M) (U := U)
    ((derivationToSqZero ((towerRightAug a b).obj ((towerStages a b).obj n)).hom.right
      (derivationEquiv ((towerRightAug a b).obj ((towerStages a b).obj n)) M g')).app U x) = _
  rw [derivationToSqZero_snd]

private theorem towerThirdLiftQ_fst
    {E : Type u} [SmallCategory E]
    {A P R : Eᵒᵖ ⥤ CommRingCat.{u}}
    (a : A ⟶ P) (b : P ⟶ R) (n : SimplexCategoryᵒᵖ)
    {M : PresheafOfModulesOfCommRing.{u} R}
    {g' : PresheafCotangent.augmentedModule
      ((towerRightAug a b).obj ((towerStages a b).obj n)) ⟶ M}
    {hg' : (towerDifferentialsMap a b).app n ≫ g' = 0}
    (U : Eᵒᵖ)
    (x : ((towerRightAug a b).obj ((towerStages a b).obj n)).left.right.obj U) :
    Stacks.PresheafOfModules.sqZeroExtFst (M := M) (U := U)
      ((towerThirdLiftQ a b n M g' hg').app U x) =
        (((towerRightAug a b).obj ((towerStages a b).obj n)).hom.right.app U).hom x := by
  change Stacks.PresheafOfModules.sqZeroExtFst (M := M) (U := U)
    ((derivationToSqZero ((towerRightAug a b).obj ((towerStages a b).obj n)).hom.right
      (derivationEquiv ((towerRightAug a b).obj ((towerStages a b).obj n)) M g')).app U x) = _
  rw [derivationToSqZero_fst]
  rfl

private theorem towerThirdLiftQ_comp_proj
    {E : Type u} [SmallCategory E]
    {A P R : Eᵒᵖ ⥤ CommRingCat.{u}}
    (a : A ⟶ P) (b : P ⟶ R) (n : SimplexCategoryᵒᵖ)
    {M : PresheafOfModulesOfCommRing.{u} R}
    {g' : PresheafCotangent.augmentedModule
      ((towerRightAug a b).obj ((towerStages a b).obj n)) ⟶ M}
    {hg' : (towerDifferentialsMap a b).app n ≫ g' = 0} :
    towerThirdLiftQ a b n M g' hg' ≫ Stacks.PresheafOfModules.sqZeroExtProj M =
      ((towerRightAug a b).obj ((towerStages a b).obj n)).hom.right := by
  apply NatTrans.ext
  funext U
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change ((Stacks.PresheafOfModules.sqZeroExtProj M).app U).hom
      (((towerThirdLiftQ a b n M g' hg').app U).hom x) =
    (((towerRightAug a b).obj ((towerStages a b).obj n)).hom.right.app U).hom x
  rw [Stacks.PresheafOfModules.sqZeroExtProj_app_apply, towerThirdLiftQ_fst]

private theorem towerThirdLiftQ_comp
    {E : Type u} [SmallCategory E]
    {A P R : Eᵒᵖ ⥤ CommRingCat.{u}}
    (a : A ⟶ P) (b : P ⟶ R)
    (B : SimplicialObject (Over (Under.mk b)))
    (ι : ∀ n, ((towerStages a b).obj n).left.right.right ⟶ (B.obj n).left.right)
    (he : ∀ n, ι n ≫ (B.obj n).hom.right = ((towerStages a b).obj n).hom.right.right)
    (hpo : ∀ n, IsPushout ((towerStages a b).obj n).left.hom.right
      ((towerStages a b).obj n).hom.left.right (ι n) (B.obj n).left.hom)
    (n : SimplexCategoryᵒᵖ)
    {M : PresheafOfModulesOfCommRing.{u} R}
    {g' : PresheafCotangent.augmentedModule
      ((towerRightAug a b).obj ((towerStages a b).obj n)) ⟶ M}
    {hg' : (towerDifferentialsMap a b).app n ≫ g' = 0} :
    ((towerStages a b).obj n).left.hom.right ≫ towerThirdLiftQ a b n M g' hg' =
      ((towerStages a b).obj n).hom.left.right ≫
        (b ≫ Stacks.PresheafOfModules.sqZeroExtInl M) := by
  let S := (towerStages a b).obj n
  let Pstage := (towerLeftAug a b).obj S
  let Qstage := (towerRightAug a b).obj S
  let Bn := B.obj n
  let kOver : Pstage ⟶ Qstage := (towerAugMap a b).app S
  let k : Pstage.left.right ⟶ Qstage.left.right := kOver.left.right
  let g : Pstage.left.right ⟶ P := S.hom.left.right
  let ιn : Qstage.left.right ⟶ Bn.left.right := ι n
  let h : P ⟶ Bn.left.right := Bn.left.hom
  have hk : k = S.left.hom.right := rfl
  have hcomm : k ≫ ιn = g ≫ h := by
    rw [hk]
    exact (hpo n).w
  have hQaug : Qstage.hom.right = S.hom.right.right := rfl
  apply NatTrans.ext
  funext U
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  apply Stacks.PresheafOfModules.sqZeroExt_ext
  · change Stacks.PresheafOfModules.sqZeroExtFst
        ((towerThirdLiftQ a b n M g' hg').app U ((k.app U) x)) =
      Stacks.PresheafOfModules.sqZeroExtFst
        ((Stacks.PresheafOfModules.sqZeroExtInl M).app U ((b.app U) ((g.app U) x)))
    rw [towerThirdLiftQ_fst]
    have hcommU := congrArg (fun m : Pstage.left.right ⟶ Bn.left.right => m.app U x) hcomm
    change (ιn.app U) ((k.app U) x) = (h.app U) ((g.app U) x) at hcommU
    calc
      (Qstage.hom.right.app U).hom ((k.app U) x)
          = (S.hom.right.right.app U).hom ((k.app U) x) := by rw [hQaug]; rfl
      _ = ((ι n ≫ Bn.hom.right).app U).hom ((k.app U) x) := by rw [he n]; rfl
      _ = (Bn.hom.right.app U).hom ((ιn.app U) ((k.app U) x)) := rfl
      _ = (Bn.hom.right.app U).hom ((h.app U) ((g.app U) x)) := by rw [hcommU]
      _ = ((h ≫ Bn.hom.right).app U).hom ((g.app U) x) := rfl
      _ = ((Under.mk b).hom.app U).hom ((g.app U) x) := by rw [Under.w Bn.hom]
      _ = (b.app U).hom ((g.app U) x) := rfl
      _ = Stacks.PresheafOfModules.sqZeroExtFst
            ((Stacks.PresheafOfModules.sqZeroExtInl M).app U ((b.app U) ((g.app U) x))) := by
            rw [Stacks.PresheafOfModules.sqZeroExtInl_app_apply]
            rfl
  · change Stacks.PresheafOfModules.sqZeroExtSnd
        ((towerThirdLiftQ a b n M g' hg').app U ((k.app U) x)) =
      Stacks.PresheafOfModules.sqZeroExtSnd
        ((Stacks.PresheafOfModules.sqZeroExtInl M).app U ((b.app U) ((g.app U) x)))
    rw [towerThirdLiftQ_snd]
    have hk' : (derivationEquiv Qstage M g').d (k.app U x) = 0 :=
      towerThirdLiftQ_kill a b n hg' U x
    rw [hk']
    change Stacks.PresheafOfModules.sqZeroExtSnd
      ((Stacks.PresheafOfModules.sqZeroExtMk (M := M) ((b.app U) ((g.app U) x)) 0)) = 0
    rw [Stacks.PresheafOfModules.sqZeroExtSnd_mk]

private noncomputable def towerThirdPushoutDesc
    {E : Type u} [SmallCategory E]
    {A P R : Eᵒᵖ ⥤ CommRingCat.{u}}
    (a : A ⟶ P) (b : P ⟶ R)
    (B : SimplicialObject (Over (Under.mk b)))
    (ι : ∀ n, ((towerStages a b).obj n).left.right.right ⟶ (B.obj n).left.right)
    (he : ∀ n, ι n ≫ (B.obj n).hom.right = ((towerStages a b).obj n).hom.right.right)
    (hpo : ∀ n, IsPushout ((towerStages a b).obj n).left.hom.right
      ((towerStages a b).obj n).hom.left.right (ι n) (B.obj n).left.hom)
    (n : SimplexCategoryᵒᵖ)
    (M : PresheafOfModulesOfCommRing.{u} R)
    (g' : PresheafCotangent.augmentedModule
      ((towerRightAug a b).obj ((towerStages a b).obj n)) ⟶ M)
    (hg' : (towerDifferentialsMap a b).app n ≫ g' = 0) :
    (B.obj n).left.right ⟶ Stacks.PresheafOfModules.sqZeroExtPresheaf M :=
  (hpo n).desc (towerThirdLiftQ a b n M g' hg')
    (b ≫ Stacks.PresheafOfModules.sqZeroExtInl M)
    (towerThirdLiftQ_comp a b B ι he hpo n)

private theorem towerThirdPushoutDesc_inl
    {E : Type u} [SmallCategory E]
    {A P R : Eᵒᵖ ⥤ CommRingCat.{u}}
    (a : A ⟶ P) (b : P ⟶ R)
    (B : SimplicialObject (Over (Under.mk b)))
    (ι : ∀ n, ((towerStages a b).obj n).left.right.right ⟶ (B.obj n).left.right)
    (he : ∀ n, ι n ≫ (B.obj n).hom.right = ((towerStages a b).obj n).hom.right.right)
    (hpo : ∀ n, IsPushout ((towerStages a b).obj n).left.hom.right
      ((towerStages a b).obj n).hom.left.right (ι n) (B.obj n).left.hom)
    (n : SimplexCategoryᵒᵖ)
    (M : PresheafOfModulesOfCommRing.{u} R)
    (g' : PresheafCotangent.augmentedModule
      ((towerRightAug a b).obj ((towerStages a b).obj n)) ⟶ M)
    (hg' : (towerDifferentialsMap a b).app n ≫ g' = 0) :
    ι n ≫ towerThirdPushoutDesc a b B ι he hpo n M g' hg' =
      towerThirdLiftQ a b n M g' hg' :=
  (hpo n).inl_desc _ _ _

private theorem towerThirdPushoutDesc_inr
    {E : Type u} [SmallCategory E]
    {A P R : Eᵒᵖ ⥤ CommRingCat.{u}}
    (a : A ⟶ P) (b : P ⟶ R)
    (B : SimplicialObject (Over (Under.mk b)))
    (ι : ∀ n, ((towerStages a b).obj n).left.right.right ⟶ (B.obj n).left.right)
    (he : ∀ n, ι n ≫ (B.obj n).hom.right = ((towerStages a b).obj n).hom.right.right)
    (hpo : ∀ n, IsPushout ((towerStages a b).obj n).left.hom.right
      ((towerStages a b).obj n).hom.left.right (ι n) (B.obj n).left.hom)
    (n : SimplexCategoryᵒᵖ)
    (M : PresheafOfModulesOfCommRing.{u} R)
    (g' : PresheafCotangent.augmentedModule
      ((towerRightAug a b).obj ((towerStages a b).obj n)) ⟶ M)
    (hg' : (towerDifferentialsMap a b).app n ≫ g' = 0) :
    (B.obj n).left.hom ≫ towerThirdPushoutDesc a b B ι he hpo n M g' hg' =
      b ≫ Stacks.PresheafOfModules.sqZeroExtInl M :=
  (hpo n).inr_desc _ _ _

private theorem towerThirdPushoutDesc_proj
    {E : Type u} [SmallCategory E]
    {A P R : Eᵒᵖ ⥤ CommRingCat.{u}}
    (a : A ⟶ P) (b : P ⟶ R)
    (B : SimplicialObject (Over (Under.mk b)))
    (ι : ∀ n, ((towerStages a b).obj n).left.right.right ⟶ (B.obj n).left.right)
    (he : ∀ n, ι n ≫ (B.obj n).hom.right = ((towerStages a b).obj n).hom.right.right)
    (hpo : ∀ n, IsPushout ((towerStages a b).obj n).left.hom.right
      ((towerStages a b).obj n).hom.left.right (ι n) (B.obj n).left.hom)
    (n : SimplexCategoryᵒᵖ)
    (M : PresheafOfModulesOfCommRing.{u} R)
    (g' : PresheafCotangent.augmentedModule
      ((towerRightAug a b).obj ((towerStages a b).obj n)) ⟶ M)
    (hg' : (towerDifferentialsMap a b).app n ≫ g' = 0) :
    towerThirdPushoutDesc a b B ι he hpo n M g' hg' ≫
        Stacks.PresheafOfModules.sqZeroExtProj M =
      (B.obj n).hom.right := by
  let Bn := B.obj n
  have hinl_proj : Stacks.PresheafOfModules.sqZeroExtInl M ≫
      Stacks.PresheafOfModules.sqZeroExtProj M = 𝟙 R := by
    apply NatTrans.ext
    funext U
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change Stacks.PresheafOfModules.sqZeroExtFst
      ((Stacks.PresheafOfModules.sqZeroExtInl M).app U x) = x
    rw [Stacks.PresheafOfModules.sqZeroExtInl_app_apply]
    rfl
  apply (hpo n).hom_ext
  · rw [← Category.assoc, towerThirdPushoutDesc_inl, towerThirdLiftQ_comp_proj]
    exact (Category.comp_id _).symm.trans
      (congrArg (fun k => k ≫ 𝟙 R) (he n)).symm
  · rw [← Category.assoc, towerThirdPushoutDesc_inr]
    change (b ≫ Stacks.PresheafOfModules.sqZeroExtInl M) ≫
      Stacks.PresheafOfModules.sqZeroExtProj M = Bn.left.hom ≫ Bn.hom.right
    rw [Category.assoc, hinl_proj, Category.comp_id]
    exact (Under.w Bn.hom).symm

private theorem towerThirdPushoutDesc_van
    {E : Type u} [SmallCategory E]
    {A P R : Eᵒᵖ ⥤ CommRingCat.{u}}
    (a : A ⟶ P) (b : P ⟶ R)
    (B : SimplicialObject (Over (Under.mk b)))
    (ι : ∀ n, ((towerStages a b).obj n).left.right.right ⟶ (B.obj n).left.right)
    (he : ∀ n, ι n ≫ (B.obj n).hom.right = ((towerStages a b).obj n).hom.right.right)
    (hpo : ∀ n, IsPushout ((towerStages a b).obj n).left.hom.right
      ((towerStages a b).obj n).hom.left.right (ι n) (B.obj n).left.hom)
    (n : SimplexCategoryᵒᵖ)
    (M : PresheafOfModulesOfCommRing.{u} R)
    (g' : PresheafCotangent.augmentedModule
      ((towerRightAug a b).obj ((towerStages a b).obj n)) ⟶ M)
    (hg' : (towerDifferentialsMap a b).app n ≫ g' = 0) :
    ∀ (U : Eᵒᵖ) (x : P.obj U),
      Stacks.PresheafOfModules.sqZeroExtSnd (M := M) (U := U)
        ((towerThirdPushoutDesc a b B ι he hpo n M g' hg').app U
          ((B.obj n).left.hom.app U x)) = 0 := by
  intro U x
  have h := congrArg
    (fun m : P ⟶ Stacks.PresheafOfModules.sqZeroExtPresheaf M => m.app U x)
    (towerThirdPushoutDesc_inr a b B ι he hpo n M g' hg')
  change (towerThirdPushoutDesc a b B ι he hpo n M g' hg').app U
      ((B.obj n).left.hom.app U x) =
    (Stacks.PresheafOfModules.sqZeroExtInl M).app U ((b.app U) x) at h
  rw [h]
  change Stacks.PresheafOfModules.sqZeroExtSnd
    ((Stacks.PresheafOfModules.sqZeroExtInl M).app U ((b.app U) x)) = 0
  rw [Stacks.PresheafOfModules.sqZeroExtInl_app_apply,
    Stacks.PresheafOfModules.sqZeroExtSnd_mk]

private noncomputable def towerThirdDB
    {E : Type u} [SmallCategory E]
    {A P R : Eᵒᵖ ⥤ CommRingCat.{u}}
    (a : A ⟶ P) (b : P ⟶ R)
    (B : SimplicialObject (Over (Under.mk b)))
    (ι : ∀ n, ((towerStages a b).obj n).left.right.right ⟶ (B.obj n).left.right)
    (he : ∀ n, ι n ≫ (B.obj n).hom.right = ((towerStages a b).obj n).hom.right.right)
    (hpo : ∀ n, IsPushout ((towerStages a b).obj n).left.hom.right
      ((towerStages a b).obj n).hom.left.right (ι n) (B.obj n).left.hom)
    (n : SimplexCategoryᵒᵖ)
    (M : PresheafOfModulesOfCommRing.{u} R)
    (g' : PresheafCotangent.augmentedModule
      ((towerRightAug a b).obj ((towerStages a b).obj n)) ⟶ M)
    (hg' : (towerDifferentialsMap a b).app n ≫ g' = 0) :
    PresheafOfModulesOfCommRing.Derivation'
      ((PresheafOfModules.pushforward.{u} (F := 𝟭 E)
        (R := R ⋙ forget₂ CommRingCat RingCat.{u})
        (Functor.whiskerRight (B.obj n).hom.right
          (forget₂ CommRingCat RingCat))).obj M) (B.obj n).left.hom :=
  sqZeroMapToDerivation (B.obj n).hom.right (B.obj n).left.hom
    (towerThirdPushoutDesc a b B ι he hpo n M g' hg')
    (towerThirdPushoutDesc_proj a b B ι he hpo n M g' hg')
    (towerThirdPushoutDesc_van a b B ι he hpo n M g' hg')

/-- On the degreewise pushout, the augmented differentials form a cokernel of the
first tower arrow. -/
private theorem towerThirdCokernel_app_isColimit
    {E : Type u} [SmallCategory E]
    {A P R : Eᵒᵖ ⥤ CommRingCat.{u}}
    (a : A ⟶ P) (b : P ⟶ R)
    (B : SimplicialObject (Over (Under.mk b)))
    (ι : ∀ n, ((towerStages a b).obj n).left.right.right ⟶ (B.obj n).left.right)
    (he : ∀ n, ι n ≫ (B.obj n).hom.right = ((towerStages a b).obj n).hom.right.right)
    (hpo : ∀ n, IsPushout ((towerStages a b).obj n).left.hom.right
      ((towerStages a b).obj n).hom.left.right (ι n) (B.obj n).left.hom)
    (κ : ∀ n, PresheafCotangent.augmentedModule
        ((towerRightAug a b).obj ((towerStages a b).obj n)) ⟶
        PresheafCotangent.augmentedModule (B.obj n))
    (hκ : ∀ n U x, (κ n).app U
      (generator ((towerRightAug a b).obj ((towerStages a b).obj n)) U x) =
      generator (B.obj n) U ((ι n).app U x))
    (n : SimplexCategoryᵒᵖ) :
    ∃ h : (towerDifferentialsMap a b).app n ≫ κ n = 0,
      Nonempty (IsColimit (CokernelCofork.ofπ (κ n) h)) := by
  let Y := towerStages a b
  let S := Y.obj n
  let Pstage := (towerLeftAug a b).obj S
  let Qstage := (towerRightAug a b).obj S
  let Bn := B.obj n
  let α := (towerDifferentialsMap a b).app n
  let kOver : Pstage ⟶ Qstage := (towerAugMap a b).app S
  let k : Pstage.left.right ⟶ Qstage.left.right := kOver.left.right
  let g : Pstage.left.right ⟶ P := S.hom.left.right
  let ιn : Qstage.left.right ⟶ Bn.left.right := ι n
  let h : P ⟶ Bn.left.right := Bn.left.hom
  have hk : k = S.left.hom.right := rfl
  have hcomm : k ≫ ιn = g ≫ h := by
    rw [hk]
    exact (hpo n).w
  have hQaug : Qstage.hom.right = S.hom.right.right := rfl
  have hzero : α ≫ κ n = 0 := by
    apply augmentedModule_hom_ext Pstage (M := augmentedModule Bn)
    intro U x
    change (κ n).app U (α.app U (generator Pstage U x)) = 0
    have hαgen : α.app U (generator Pstage U x) =
        generator Qstage U (k.app U x) := by
      change (augmentedModuleMap kOver).app U (generator Pstage U x) =
        generator Qstage U (kOver.left.right.app U x)
      exact augmentedModuleMap_generator kOver U x
    rw [hαgen, hκ n U (k.app U x)]
    have hval := congrArg (fun m : Pstage.left.right ⟶ Bn.left.right => m.app U x) hcomm
    change (ιn.app U) (k.app U x) = (h.app U) (g.app U x) at hval
    change generator Bn U ((ιn.app U) (k.app U x)) = 0
    rw [hval]
    exact generator_algebraMap Bn U (g.app U x)
  refine ⟨hzero, ⟨?_⟩⟩
  refine CokernelCofork.IsColimit.ofπ (f := α) (κ n) hzero ?_ ?_ ?_
  · intro M g' hg'
    exact (derivationEquiv Bn M).symm (towerThirdDB a b B ι he hpo n M g' hg')
  · intro M g' hg'
    apply augmentedModule_hom_ext Qstage (M := M)
    intro U q
    let eB := derivationEquiv Bn M
    let DB := towerThirdDB a b B ι he hpo n M g' hg'
    change (eB.symm DB).app U ((κ n).app U (generator Qstage U q)) =
      g'.app U (generator Qstage U q)
    rw [hκ n U q]
    have hval : (eB.symm DB).app U (generator (B.obj n) U ((ι n).app U q)) =
        DB.d ((ι n).app U q) := by
      have hh := (derivationEquiv_d (B.obj n) M (eB.symm DB) U ((ι n).app U q)).symm
      rw [show eB (eB.symm DB) = DB from Equiv.apply_symm_apply eB DB] at hh
      exact hh
    rw [hval]
    change Stacks.PresheafOfModules.sqZeroExtSnd (M := M) (U := U)
        ((towerThirdPushoutDesc a b B ι he hpo n M g' hg').app U
          ((ι n).app U q)) = g'.app U (generator Qstage U q)
    have hdesc_inl_apply := congrArg
      (fun m : Qstage.left.right ⟶ Stacks.PresheafOfModules.sqZeroExtPresheaf M =>
        m.app U q) (towerThirdPushoutDesc_inl a b B ι he hpo n M g' hg')
    change (towerThirdPushoutDesc a b B ι he hpo n M g' hg').app U
        ((ι n).app U q) = (towerThirdLiftQ a b n M g' hg').app U q at hdesc_inl_apply
    rw [hdesc_inl_apply, towerThirdLiftQ_snd]
    exact derivationEquiv_d Qstage M g' U q
  · intro M g' hg' m hm
    let eQ := derivationEquiv Qstage M
    let DQ := eQ g'
    let eB := derivationEquiv Bn M
    let D' := eB m
    let liftD' : Bn.left.right ⟶ Stacks.PresheafOfModules.sqZeroExtPresheaf M :=
      derivationToSqZero Bn.hom.right D'
    have hD'ι : ∀ (U : Eᵒᵖ) (q : Qstage.left.right.obj U),
        D'.d ((ι n).app U q) = DQ.d q := by
      intro U q
      have hm' := congrArg
        (fun f : augmentedModule Qstage ⟶ M => f.app U (generator Qstage U q)) hm
      change m.app U ((κ n).app U (generator Qstage U q)) =
        g'.app U (generator Qstage U q) at hm'
      rw [hκ n U q] at hm'
      have hd : D'.d ((ι n).app U q) =
          m.app U (generator (B.obj n) U ((ι n).app U q)) :=
        derivationEquiv_d (B.obj n) M m U ((ι n).app U q)
      rw [hd, hm']
      exact (derivationEquiv_d Qstage M g' U q).symm
    have hliftD'_inl : ιn ≫ liftD' = towerThirdLiftQ a b n M g' hg' := by
      apply NatTrans.ext
      funext U
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro q
      apply Stacks.PresheafOfModules.sqZeroExt_ext
      · change Stacks.PresheafOfModules.sqZeroExtFst
            ((liftD'.app U).hom ((ιn.app U) q)) =
          Stacks.PresheafOfModules.sqZeroExtFst
            ((towerThirdLiftQ a b n M g' hg').app U q)
        rw [derivationToSqZero_fst, towerThirdLiftQ_fst]
        calc
          (Bn.hom.right.app U).hom ((ιn.app U) q)
              = ((ι n ≫ Bn.hom.right).app U).hom q := rfl
          _ = (S.hom.right.right.app U).hom q := by rw [he n]; rfl
          _ = (Qstage.hom.right.app U).hom q := by rw [hQaug]; rfl
      · change Stacks.PresheafOfModules.sqZeroExtSnd
            ((liftD'.app U).hom ((ιn.app U) q)) =
          Stacks.PresheafOfModules.sqZeroExtSnd
            ((towerThirdLiftQ a b n M g' hg').app U q)
        rw [derivationToSqZero_snd, towerThirdLiftQ_snd]
        exact hD'ι U q
    have hliftD'_inr : h ≫ liftD' =
        b ≫ Stacks.PresheafOfModules.sqZeroExtInl M := by
      apply NatTrans.ext
      funext U
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro p
      apply Stacks.PresheafOfModules.sqZeroExt_ext
      · change Stacks.PresheafOfModules.sqZeroExtFst
            ((liftD'.app U).hom ((h.app U) p)) =
          Stacks.PresheafOfModules.sqZeroExtFst
            ((Stacks.PresheafOfModules.sqZeroExtInl M).app U ((b.app U) p))
        rw [derivationToSqZero_fst]
        have hw := congrArg (fun m : P ⟶ R => m.app U p) (Under.w Bn.hom)
        change (Bn.hom.right.app U).hom ((Bn.left.hom.app U) p) =
          (b.app U).hom p at hw
        change (Bn.hom.right.app U).hom ((h.app U) p) =
          Stacks.PresheafOfModules.sqZeroExtFst
            ((Stacks.PresheafOfModules.sqZeroExtInl M).app U ((b.app U) p))
        rw [Stacks.PresheafOfModules.sqZeroExtInl_app_apply, hw]
        rfl
      · change Stacks.PresheafOfModules.sqZeroExtSnd
            ((liftD'.app U).hom ((h.app U) p)) =
          Stacks.PresheafOfModules.sqZeroExtSnd
            ((Stacks.PresheafOfModules.sqZeroExtInl M).app U ((b.app U) p))
        rw [derivationToSqZero_snd]
        have h0 : D'.d ((h.app U) p) = 0 := by
          change D'.d ((Bn.left.hom.app U) p) = 0
          exact D'.d_app (X := U) p
        rw [h0]
        change 0 = Stacks.PresheafOfModules.sqZeroExtSnd
          (Stacks.PresheafOfModules.sqZeroExtMk (M := M) ((b.app U) p) 0)
        rw [Stacks.PresheafOfModules.sqZeroExtSnd_mk]
    have hlift_eq : liftD' = towerThirdPushoutDesc a b B ι he hpo n M g' hg' := by
      apply (hpo n).hom_ext
      · rw [hliftD'_inl, towerThirdPushoutDesc_inl]
      · rw [hliftD'_inr, towerThirdPushoutDesc_inr]
    have hD'_eq : D' = towerThirdDB a b B ι he hpo n M g' hg' := by
      ext U y
      have hh := congrArg
        (fun m : Bn.left.right ⟶ Stacks.PresheafOfModules.sqZeroExtPresheaf M =>
          Stacks.PresheafOfModules.sqZeroExtSnd (M := M) (U := U) ((m.app U).hom y)) hlift_eq
      change Stacks.PresheafOfModules.sqZeroExtSnd (M := M) (U := U)
          ((liftD'.app U).hom y) =
        Stacks.PresheafOfModules.sqZeroExtSnd (M := M) (U := U)
          (((towerThirdPushoutDesc a b B ι he hpo n M g' hg').app U).hom y) at hh
      rw [derivationToSqZero_snd] at hh
      change D'.d y = Stacks.PresheafOfModules.sqZeroExtSnd (M := M) (U := U)
        (((towerThirdPushoutDesc a b B ι he hpo n M g' hg').app U).hom y)
      exact hh
    have hm_eq : m = (derivationEquiv Bn M).symm
        (towerThirdDB a b B ι he hpo n M g' hg') := by
      apply (derivationEquiv Bn M).injective
      rw [Equiv.apply_symm_apply]
      exact hD'_eq
    exact hm_eq

/-- The relative augmented differentials after degreewise pushout identify the cokernel of the first tower arrow. The quotient map sends each differential to the differential of its image. -/
@[blueprint "HodgeAtoms.Stack.towerThirdCokernel"]
theorem towerThirdCokernel {E : Type u} [SmallCategory E] {J : GrothendieckTopology E}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A P R : Sheaf J CommRingCat.{u}} (a : A ⟶ P) (b : P ⟶ R) :
    let Y := towerStages a.hom b.hom
    ∀ (B : SimplicialObject (Over (Under.mk b.hom)))
      (ι : ∀ n, (Y.obj n).left.right.right ⟶ (B.obj n).left.right),
      (∀ {n m} (θ : n ⟶ m), (Y.map θ).left.right.right ≫ ι m = ι n ≫ (B.map θ).left.right) →
      (∀ n, ι n ≫ (B.obj n).hom.right = (Y.obj n).hom.right.right) →
      (∀ n, IsPushout (Y.obj n).left.hom.right (Y.obj n).hom.left.right (ι n) (B.obj n).left.hom) →
      ∃ (π : Y ⋙ towerRightAug a.hom b.hom ⋙ augmentedDifferentials (a.hom ≫ b.hom) ⟶
          B ⋙ augmentedDifferentials b.hom)
        (e : (cotangentTowerRow a b).X₃ ≅ (towerCochainFunctor R).obj (B ⋙ augmentedDifferentials b.hom)),
        (∀ n U x, (π.app n).app U
          (generator ((towerRightAug a.hom b.hom).obj (Y.obj n)) U x) =
            generator (B.obj n) U ((ι n).app U x)) ∧
        (cotangentTowerRow a b).g ≫ e.hom = (towerCochainFunctor R).map π := by
  intro Y B ι hn he hpo
  have hc : ∀ n, ((Y ⋙ towerRightAug a.hom b.hom).obj n).left.hom ≫ ι n =
      a.hom ≫ (B.obj n).left.hom := by
    intro n
    let S := Y.obj n
    change S.left.right.hom ≫ ι n = a.hom ≫ (B.obj n).left.hom
    calc
      S.left.right.hom ≫ ι n
          = (S.left.left.hom ≫ S.left.hom.right) ≫ ι n := by
              rw [Under.w S.left.hom]
      _ = S.left.left.hom ≫ (S.left.hom.right ≫ ι n) := by rw [Category.assoc]
      _ = S.left.left.hom ≫ (S.hom.left.right ≫ (B.obj n).left.hom) := by
              rw [(hpo n).w]
      _ = (S.left.left.hom ≫ S.hom.left.right) ≫ (B.obj n).left.hom := by
              rw [Category.assoc]
      _ = a.hom ≫ (B.obj n).left.hom := by
            rw [Under.w S.hom.left]
            rfl
  obtain ⟨π, hπgen⟩ := augmentedDifferentials_changeBase a.hom b.hom
    (Y ⋙ towerRightAug a.hom b.hom) B ι hn he hc
  have hpot : ∀ n : SimplexCategoryᵒᵖ,
      ∃ h : (towerDifferentialsMap a.hom b.hom).app n ≫ π.app n = 0,
        Nonempty (IsColimit (CokernelCofork.ofπ (π.app n) h)) := by
    intro n
    exact towerThirdCokernel_app_isColimit a.hom b.hom B ι he hpo
      (fun n => π.app n) hπgen n
  have hzero_app : ∀ n : SimplexCategoryᵒᵖ,
      (towerDifferentialsMap a.hom b.hom).app n ≫ π.app n = 0 :=
    fun n => (hpot n).choose
  have hcolim_app : ∀ n : SimplexCategoryᵒᵖ,
      Nonempty (IsColimit (CokernelCofork.ofπ (π.app n) (hzero_app n))) :=
    fun n => (hpot n).choose_spec
  let f0 := towerDifferentialsMap a.hom b.hom
  let S_simp : ShortComplex
      (SimplicialObject (PresheafOfModulesOfCommRing.{u} R.obj)) :=
    ShortComplex.mk f0 π (by
      apply NatTrans.ext
      funext n
      exact hzero_app n)
  let Fsh := PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)
  haveI hlocInj : CategoryTheory.Presheaf.IsLocallyInjective J
      (𝟙 (ringCatSheaf R).obj) := ringCatSheaf_locallyInjective_id R
  haveI hlocSurj : CategoryTheory.Presheaf.IsLocallySurjective J
      (𝟙 (ringCatSheaf R).obj) := ringCatSheaf_locallySurjective_id R
  haveI hlim : PreservesFiniteLimits Fsh := inferInstance
  haveI hcolim : PreservesFiniteColimits Fsh := by
    have hbig := (PresheafOfModules.sheafificationAdjunction
      (𝟙 (ringCatSheaf R).obj)).leftAdjoint_preservesColimits
    exact ⟨fun _ _ _ => hbig.preservesColimitsOfShape⟩
  haveI hzero : Fsh.PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_preserves_terminal_object
  haveI hAddFsh : Fsh.Additive :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).left_adjoint_additive
  have hSE_sh : ∀ k : ℕ,
      ((S_simp.map ((evaluation SimplexCategoryᵒᵖ
        (PresheafOfModulesOfCommRing.{u} R.obj)).obj
          (op (SimplexCategory.mk k)))).map Fsh).ShortExact := by
    intro k
    let n : SimplexCategoryᵒᵖ := op (SimplexCategory.mk k)
    rcases hcolim_app n with ⟨hc⟩
    let αn := (towerDifferentialsMap a.hom b.hom).app n
    have hmono : Mono αn := by
      rw [PresheafOfModules.mono_iff_surjective]
      intro U
      have h := towerDifferentialsMap_app_mono a.hom b.hom U k
      exact (ModuleCat.mono_iff_injective _).mp h
    have hzero_n := hzero_app n
    let Sn : ShortComplex (PresheafOfModulesOfCommRing.{u} R.obj) :=
      ShortComplex.mk αn (π.app n) hzero_n
    have hexact : Sn.Exact := ShortComplex.exact_of_g_is_cokernel Sn hc
    have hepi : Epi (π.app n) := Cofork.IsColimit.epi hc
    have hSE_n : Sn.ShortExact := ShortComplex.ShortExact.mk' hexact hmono hepi
    have hSE_pres_n : (S_simp.map ((evaluation SimplexCategoryᵒᵖ
      (PresheafOfModulesOfCommRing.{u} R.obj)).obj n)).ShortExact := by
      change Sn.ShortExact
      exact hSE_n
    exact hSE_pres_n.map_of_exact Fsh
  let F := towerCochainFunctor R
  haveI hAddF : F.Additive := by
    change (towerCochainFunctor R).Additive
    dsimp only [towerCochainFunctor]
    infer_instance
  let S_coh := S_simp.map F
  have hSE_coh : S_coh.ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro i
    by_cases hi : ∃ k : ℕ, (ComplexShape.embeddingDownNat).f k = i
    · obtain ⟨k, rfl⟩ := hi
      change (S_coh.map (HomologicalComplex.eval (SheafOfModules.{u} (ringCatSheaf R))
        (ComplexShape.up ℤ) (-(k : ℤ)))).ShortExact
      change (S_simp.map (F ⋙ HomologicalComplex.eval (SheafOfModules.{u} (ringCatSheaf R))
        (ComplexShape.up ℤ) (-(k : ℤ)))).ShortExact
      refine (ShortComplex.shortExact_iff_of_iso
        (S_simp.mapNatIso (evalTowerCochainIso R k))).2 ?_
      change (S_simp.map (((evaluation SimplexCategoryᵒᵖ
        (PresheafOfModulesOfCommRing.{u} R.obj)).obj
          (op (SimplexCategory.mk k))) ⋙ Fsh)).ShortExact
      rw [ShortComplex.map_comp]
      exact hSE_sh k
    · let Gsh : SimplicialObject (PresheafOfModulesOfCommRing.{u} R.obj) ⥤
          SimplicialObject (SheafOfModules.{u} (ringCatSheaf R)) :=
        (Functor.whiskeringRight _ _ _).obj Fsh
      have hzeroX : ∀ (X : SimplicialObject (PresheafOfModulesOfCommRing.{u} R.obj)),
          IsZero (((towerCochainFunctor R).obj X).X i) := by
        intro X
        let K := (AlgebraicTopology.alternatingFaceMapComplex
          (SheafOfModules.{u} (ringCatSheaf R))).obj (Gsh.obj X)
        change IsZero ((HomologicalComplex.extend K
          ComplexShape.embeddingDownNat).X i)
        exact HomologicalComplex.isZero_extend_X K
          ComplexShape.embeddingDownNat i (by tauto)
      refine (ShortComplex.Splitting.ofIsZero _ ?_ ?_ ?_).shortExact
      · change IsZero (((towerCochainFunctor R).obj S_simp.X₁).X i)
        exact hzeroX S_simp.X₁
      · change IsZero (((towerCochainFunctor R).obj S_simp.X₂).X i)
        exact hzeroX S_simp.X₂
      · change IsZero (((towerCochainFunctor R).obj S_simp.X₃).X i)
        exact hzeroX S_simp.X₃
  obtain ⟨e, he⟩ := Stacks.CategoryTheory.ShortComplex.exists_cokernelIso_of_shortExact
    (f := S_coh.f) (g := S_coh.g) S_coh.zero hSE_coh
  refine ⟨π, ?_, hπgen, ?_⟩
  · simpa [S_coh, S_simp, F, f0, cotangentTowerRow] using e
  · simpa [S_coh, S_simp, F, f0, cotangentTowerRow] using he

end HodgeAtoms.Stack
