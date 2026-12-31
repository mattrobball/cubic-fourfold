module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.dual_reindex_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.pullback_cochain_dual
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_terms_etale
public section
set_option autoImplicit false
set_option synthInstance.maxSize 512
open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w}) (f : Sheaf.RingedToposMorphism R S) [(Sheaf.modulePullback R S f).Additive]


set_option backward.isDefEq.respectTransparency false in
/-- Pullback on top cycles of signed dual presentations is induced by the
ordinary monoidal dual comparison in degree minus one. -/
theorem markedDualReindexOne
    (X X₀ : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
    (Z Z₀ : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ)
    (γ : X₀ ≅ (sheafCochainDual R).obj (op X))
    (γ' : Z₀ ≅ (sheafCochainDual S).obj (op Z)) :
    letI : (Sheaf.modulePullback R S f).Monoidal := Sheaf.modulePullbackMonoidal R S f
    let Fc := (Sheaf.modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)
    let r : ((sheafCochainDual R).obj (op X)).X 1 ≅ (ihom (X.X (-1))).obj (𝟙_ _) :=
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 1
    let t : ((sheafCochainDual S).obj (op (Fc.obj X))).X 1 ≅
        (ihom ((Sheaf.modulePullback R S f).obj (X.X (-1)))).obj (𝟙_ _) :=
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 1
    ∀ (q : Fc.obj X ≅ Z) (w : Fc.obj X₀ ⟶ Z₀),
      Fc.map γ.hom ≫ pullbackCochainDualComparison R S f X =
        w ≫ γ'.hom ≫ (sheafCochainDual S).map q.hom.op →
    ∀ {M : SheafOfModules.{w} (ringCatSheaf R)} {N : SheafOfModules.{w} (ringCatSheaf S)} (x : M ⟶ X₀.X 1) (z : N ⟶ Z₀.X 1)
      (j : M ⟶ (ihom (X.X (-1))).obj (𝟙_ _))
      (k : N ⟶ (ihom ((Sheaf.modulePullback R S f).obj (X.X (-1)))).obj (𝟙_ _)),
      x ≫ γ.hom.f 1 ≫ r.hom = -j →
      z ≫ γ'.hom.f 1 ≫ ((sheafCochainDual S).map q.hom.op).f 1 ≫ t.hom = -k →
    ∀ (m : (Sheaf.modulePullback R S f).obj M ⟶ N),
      m ≫ k = (Sheaf.modulePullback R S f).map j ≫
        monoidalInternalDualComparison (Sheaf.modulePullback R S f) (X.X (-1)) →
      (Sheaf.modulePullback R S f).map x ≫ w.f 1 = m ≫ z := by
  intro Fc r t q w hw M N x z j k hx hz m hm
  let : (Sheaf.modulePullback R S f).Monoidal := Sheaf.modulePullbackMonoidal R S f
  exact markedDualReindexComponent (Sheaf.modulePullback R S f) x γ r.hom j
    z γ' ((sheafCochainDual S).mapIso q.op) t k w
    (pullbackCochainDualComparison R S f X)
    (monoidalInternalDualComparison (Sheaf.modulePullback R S f) (X.X (-1))) m
    hx hz hw (pullbackCochainDualComparison_f R S f X 1) hm

end HodgeAtoms.Stack
