module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_coherence_public.ringedToposTotalLeftPullback_coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Limits.Shapes.Countable

public noncomputable section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

/-- For every invertible ring-compatible 2-morphism of small ringed-topos morphisms, there is a
unique natural isomorphism between the total left derived pullbacks compatible through the total
left derived counits with the ordinary 2-morphism comparison from `modulePullback_coherence`
(the compatibility condition characterizing the 2-morphism comparison in
`ringedToposTotalLeftPullback_coherence`). -/
theorem totalPullbackTwoMorphismComparison_existsUnique
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {f f' : RingedToposMorphism R S}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [(modulePullback R S f).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R S f').Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (a : RingedToposMorphism.Iso f f') :
    ∃! (e :
      Functor.totalLeftDerived
          ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
          DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) ≅
        Functor.totalLeftDerived
          ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
          DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))),
      ∀ (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ),
        e.hom.app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj X)) ≫
          (Functor.totalLeftDerivedCounit
            ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
            ((HomotopyCategory.quotient _ _).obj X) =
        (Functor.totalLeftDerivedCounit
            ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
            ((HomotopyCategory.quotient _ _).obj X) ≫
          DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map
            ((NatIso.mapHomologicalComplex
              (modulePullbackTwoIso a)
              (ComplexShape.up ℤ)).hom.app X)) := by
  let hSpec := (((ringedToposTotalLeftPullback_coherence.{w}.2.2).choose_spec).choose_spec).choose_spec
  let e₀ := Classical.choose (((ringedToposTotalLeftPullback_coherence.{w}.2.2).choose_spec).choose_spec) a
  refine ⟨e₀, hSpec.2.2.1 a, ?_⟩
  intro e he
  let c := ComplexShape.up ℤ
  let qR := HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R)) c
  let qS := HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S)) c
  let WR := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) c
  let Ff := (modulePullback R S f).mapHomotopyCategory c ⋙ DerivedCategory.Qh
  let Ff' := (modulePullback R S f').mapHomotopyCategory c ⋙ DerivedCategory.Qh
  let Lf := Functor.totalLeftDerived Ff DerivedCategory.Qh WR
  let εf := Functor.totalLeftDerivedCounit Ff DerivedCategory.Qh WR
  let εf' := Functor.totalLeftDerivedCounit Ff' DerivedCategory.Qh WR
  have he₀ := hSpec.2.2.1 a
  have heq : e₀.hom ≫ e.inv = 𝟙 Lf := by
    apply Lf.leftDerived_ext εf WR
    ext Y
    obtain ⟨X, rfl⟩ := HomotopyCategory.quotient_obj_surjective Y
    let τX : Ff.obj (qR.obj X) ≅ Ff'.obj (qR.obj X) :=
      DerivedCategory.Qh.mapIso (qS.mapIso
        ((NatIso.mapHomologicalComplex
          (modulePullbackTwoIso a) c).app X))
    have heX : e.hom.app (DerivedCategory.Qh.obj (qR.obj X)) ≫ εf'.app (qR.obj X) =
        εf.app (qR.obj X) ≫ τX.hom := he X
    have he₀X : e₀.hom.app (DerivedCategory.Qh.obj (qR.obj X)) ≫ εf'.app (qR.obj X) =
        εf.app (qR.obj X) ≫ τX.hom := he₀ X
    have h1' : εf.app (qR.obj X) =
        e.hom.app (DerivedCategory.Qh.obj (qR.obj X)) ≫ εf'.app (qR.obj X) ≫ τX.inv := by
      have h := congrArg (· ≫ τX.inv) heX
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h.symm
    dsimp only [Functor.whiskerLeft_app, NatTrans.comp_app, NatTrans.id_app, Functor.comp_obj]
    rw [Category.id_comp, Category.assoc]
    nth_rw 1 [h1']
    rw [← Category.assoc (e.inv.app _), Iso.inv_hom_id_app, Category.id_comp,
      ← Category.assoc, he₀X, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply Iso.ext
  ext Y
  have hY := congrArg (fun η => η.app Y ≫ e.hom.app Y) heq
  dsimp only [Lf, Ff, WR, c, NatTrans.comp_app, NatTrans.id_app] at hY
  simpa only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, Category.id_comp] using hY.symm

/-- For every invertible ring-compatible 2-morphism of small ringed-topos morphisms, the unique
2-morphism comparison isomorphism selected after the identity and composition comparisons in
`ringedToposTotalLeftPullback_coherence`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5"]
noncomputable def totalPullbackTwoMorphismComparison
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {f f' : RingedToposMorphism R S}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [(modulePullback R S f).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R S f').Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (a : RingedToposMorphism.Iso f f') :
    Functor.totalLeftDerived
        ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
        DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) ≅
      Functor.totalLeftDerived
        ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
        DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
  (totalPullbackTwoMorphismComparison_existsUnique a).choose


end CategoryTheory.Sheaf
