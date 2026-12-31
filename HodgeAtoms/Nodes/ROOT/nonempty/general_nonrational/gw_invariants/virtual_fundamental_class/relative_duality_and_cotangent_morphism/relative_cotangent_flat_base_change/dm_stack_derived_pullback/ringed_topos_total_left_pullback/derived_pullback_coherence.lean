module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackIdIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.associator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.left_unitor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.right_unitor
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import Mathlib.Data.Int.Interval
import Mathlib.Order.SuccPred.Int
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed

@[expose] public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe u v w

namespace CategoryTheory.Sheaf

/-- Two natural isomorphisms out of a left derived functor `L₁` agree if their composites with
a family of maps out of the target functor match the counit `ε₁` followed by the same family of
isomorphisms on all cochain complexes in an arbitrary abelian category with a derived category. -/
theorem derivedPullback_iso_eq_of_counit
    {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
    {H : Type _} [Category H]
    {F₁ F₂ : HomotopyCategory A (ComplexShape.up ℤ) ⥤ H}
    {L₁ G : DerivedCategory A ⥤ H}
    (ε₁ : DerivedCategory.Qh ⋙ L₁ ⟶ F₁)
    [L₁.IsLeftDerivedFunctor ε₁ (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (e₁ e₂ : L₁ ≅ G)
    (α : ∀ X : CochainComplex A ℤ,
      G.obj (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj X)) ⟶
        F₂.obj ((HomotopyCategory.quotient _ _).obj X))
    (τ : ∀ X : CochainComplex A ℤ,
      F₁.obj ((HomotopyCategory.quotient _ _).obj X) ≅
        F₂.obj ((HomotopyCategory.quotient _ _).obj X))
    (h₁ : ∀ X, e₁.hom.app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj X)) ≫ α X =
      ε₁.app ((HomotopyCategory.quotient _ _).obj X) ≫ (τ X).hom)
    (h₂ : ∀ X, e₂.hom.app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj X)) ≫ α X =
      ε₁.app ((HomotopyCategory.quotient _ _).obj X) ≫ (τ X).hom) :
    e₁ = e₂ := by
  have heq : e₂.hom ≫ e₁.inv = 𝟙 L₁ := by
    apply L₁.leftDerived_ext ε₁ (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
    ext Y
    obtain ⟨X, rfl⟩ := HomotopyCategory.quotient_obj_surjective Y
    have h1' : ε₁.app ((HomotopyCategory.quotient _ _).obj X) =
        e₁.hom.app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj X)) ≫
          α X ≫ (τ X).inv := by
      have h := congrArg (· ≫ (τ X).inv) (h₁ X)
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h.symm
    dsimp only [Functor.whiskerLeft_app, NatTrans.comp_app, NatTrans.id_app, Functor.comp_obj]
    rw [Category.id_comp, Category.assoc]
    nth_rw 1 [h1']
    rw [← Category.assoc (e₁.inv.app _), Iso.inv_hom_id_app, Category.id_comp,
      ← Category.assoc, h₂ X, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply Iso.ext
  ext Y
  have hY := congrArg (fun η => η.app Y ≫ e₁.hom.app Y) heq
  simpa only [NatTrans.comp_app, NatTrans.id_app, Category.assoc, Iso.inv_hom_id_app,
    Category.comp_id, Category.id_comp] using hY.symm

/-- Associativity coherence for derived pullback comparison isomorphisms follows from counit
compatibility with the ordinary module-pullback comparisons of `modulePullback_coherence`. -/
theorem derivedPullback_assoc_of_compat
    (compIso : ∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
      [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
      [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
      {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
      [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
      [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
      {B : Type w} [Category.{w} B] {H : GrothendieckTopology B}
      [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
      [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
      {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
      {T : Sheaf H CommRingCat.{w}}
      (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
      [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
      [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
      [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
      [(modulePullback R S f).Additive]
      [Functor.HasLeftDerivedFunctor
        ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
      [(modulePullback S T g).Additive]
      [Functor.HasLeftDerivedFunctor
        ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
      [(modulePullback R T (RingedToposMorphism.comp f g)).Additive]
      [Functor.HasLeftDerivedFunctor
        ((modulePullback R T (RingedToposMorphism.comp f g)).mapHomotopyCategory
            (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))],
      (Functor.totalLeftDerived
          ((modulePullback R T (RingedToposMorphism.comp f g)).mapHomotopyCategory
              (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))) ≅
        (Functor.totalLeftDerived
            ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))) ⋙
        (Functor.totalLeftDerived
            ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))))
    (twoIso : ∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
      [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
      [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
      {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
      [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
      [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
      {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
      {f f' : RingedToposMorphism R S}
      [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
      [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
      [(modulePullback R S f).Additive]
      [Functor.HasLeftDerivedFunctor
        ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
      [(modulePullback R S f').Additive]
      [Functor.HasLeftDerivedFunctor
        ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
      (_ : RingedToposMorphism.Iso f f'),
      (Functor.totalLeftDerived
          ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))) ≅
        (Functor.totalLeftDerived
            ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))))
    (compCompat : ∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
      [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
      [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
      {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
      [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
      [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
      {B : Type w} [Category.{w} B] {H : GrothendieckTopology B}
      [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
      [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
      {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
      {T : Sheaf H CommRingCat.{w}}
      (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
      [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
      [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
      [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
      [(modulePullback R S f).Additive]
      [Functor.HasLeftDerivedFunctor
        ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
      [(modulePullback S T g).Additive]
      [Functor.HasLeftDerivedFunctor
        ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
      [(modulePullback R T (RingedToposMorphism.comp f g)).Additive]
      [Functor.HasLeftDerivedFunctor
        ((modulePullback R T (RingedToposMorphism.comp f g)).mapHomotopyCategory
            (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
      (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ),
      (compIso f g).hom.app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj X)) ≫
        (Functor.totalLeftDerived
            ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).map
          ((Functor.totalLeftDerivedCounit
              ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
                DerivedCategory.Qh)
              DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
            ((HomotopyCategory.quotient _ _).obj X)) ≫
        (Functor.totalLeftDerivedCounit
          ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
          ((HomotopyCategory.quotient _ _).obj
            (((modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)) =
      (Functor.totalLeftDerivedCounit
          ((modulePullback R T (RingedToposMorphism.comp f g)).mapHomotopyCategory
              (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
          ((HomotopyCategory.quotient _ _).obj X) ≫
        DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map
          ((Functor.mapHomologicalComplexCompIso
            (modulePullbackCompIso f g).symm
            (ComplexShape.up ℤ)).inv.app X)))
    (twoCompat : ∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
      [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
      [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
      {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
      [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
      [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
      {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
      {f f' : RingedToposMorphism R S}
      [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
      [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
      [(modulePullback R S f).Additive]
      [Functor.HasLeftDerivedFunctor
        ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
      [(modulePullback R S f').Additive]
      [Functor.HasLeftDerivedFunctor
        ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
      (a : RingedToposMorphism.Iso f f')
      (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ),
      (twoIso a).hom.app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj X)) ≫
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
            (ComplexShape.up ℤ)).hom.app X)))
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {B : Type w} [Category.{w} B] {H : GrothendieckTopology B}
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {E : Type w} [Category.{w} E] {I : GrothendieckTopology E}
    [I.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify I AddCommGrpCat.{w}] [I.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {T : Sheaf H CommRingCat.{w}} {U : Sheaf I CommRingCat.{w}}
    (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
    (h : RingedToposMorphism T U)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf U))]
    [(modulePullback R S f).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback S T g).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback T U h).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback T U h).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R T (RingedToposMorphism.comp f g)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R T (RingedToposMorphism.comp f g)).mapHomotopyCategory
          (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback S U (RingedToposMorphism.comp g h)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback S U (RingedToposMorphism.comp g h)).mapHomotopyCategory
          (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R U (RingedToposMorphism.comp (RingedToposMorphism.comp f g) h)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R U
          (RingedToposMorphism.comp (RingedToposMorphism.comp f g) h)).mapHomotopyCategory
          (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R U (RingedToposMorphism.comp f (RingedToposMorphism.comp g h))).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R U
          (RingedToposMorphism.comp f (RingedToposMorphism.comp g h))).mapHomotopyCategory
          (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))] :
    twoIso (RingedToposMorphism.associator f g h) ≪≫
        compIso f (RingedToposMorphism.comp g h) ≪≫
        Functor.isoWhiskerLeft _ (compIso g h) =
      compIso (RingedToposMorphism.comp f g) h ≪≫
        Functor.isoWhiskerRight (compIso f g) _ ≪≫
        Functor.associator _ _ _ := by
  let c := ComplexShape.up ℤ
  let qR := HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R)) c
  let qS := HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S)) c
  let qT := HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf T)) c
  let qU := HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf U)) c
  let WR := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) c
  let WS := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) c
  let WT := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf T)) c
  let Ff := (modulePullback R S f).mapHomotopyCategory c ⋙ DerivedCategory.Qh
  let Fg := (modulePullback S T g).mapHomotopyCategory c ⋙ DerivedCategory.Qh
  let Fh := (modulePullback T U h).mapHomotopyCategory c ⋙ DerivedCategory.Qh
  let Ffg := (modulePullback R T (f.comp g)).mapHomotopyCategory c ⋙ DerivedCategory.Qh
  let Fgh := (modulePullback S U (g.comp h)).mapHomotopyCategory c ⋙ DerivedCategory.Qh
  let FfghL := (modulePullback R U ((f.comp g).comp h)).mapHomotopyCategory c ⋙ DerivedCategory.Qh
  let FfghR := (modulePullback R U (f.comp (g.comp h))).mapHomotopyCategory c ⋙ DerivedCategory.Qh
  let Lf := Functor.totalLeftDerived Ff DerivedCategory.Qh WR
  let Lg := Functor.totalLeftDerived Fg DerivedCategory.Qh WS
  let Lh := Functor.totalLeftDerived Fh DerivedCategory.Qh WT
  let Lgh := Functor.totalLeftDerived Fgh DerivedCategory.Qh WS
  let LfghL := Functor.totalLeftDerived FfghL DerivedCategory.Qh WR
  let εf := Functor.totalLeftDerivedCounit Ff DerivedCategory.Qh WR
  let εg := Functor.totalLeftDerivedCounit Fg DerivedCategory.Qh WS
  let εh := Functor.totalLeftDerivedCounit Fh DerivedCategory.Qh WT
  let εfg := Functor.totalLeftDerivedCounit Ffg DerivedCategory.Qh WR
  let εgh := Functor.totalLeftDerivedCounit Fgh DerivedCategory.Qh WS
  let εL := Functor.totalLeftDerivedCounit FfghL DerivedCategory.Qh WR
  let εR := Functor.totalLeftDerivedCounit FfghR DerivedCategory.Qh WR
  let fC := (modulePullback R S f).mapHomologicalComplex c
  let gC := (modulePullback S T g).mapHomologicalComplex c
  let hC := (modulePullback T U h).mapHomologicalComplex c
  let F₂ := ((modulePullback R S f).mapHomotopyCategory c ⋙
    (modulePullback S T g).mapHomotopyCategory c ⋙
    (modulePullback T U h).mapHomotopyCategory c) ⋙ DerivedCategory.Qh
  let α : ∀ X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ,
      (Lf ⋙ Lg ⋙ Lh).obj (DerivedCategory.Qh.obj (qR.obj X)) ⟶ F₂.obj (qR.obj X) :=
    fun X =>
      Lh.map (Lg.map (εf.app (qR.obj X))) ≫
        Lh.map (εg.app (qS.obj (fC.obj X))) ≫
        εh.app (qT.obj (gC.obj (fC.obj X)))
  let ordIso : ∀ X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ,
      ((modulePullback R U ((f.comp g).comp h)).mapHomologicalComplex c).obj X ≅
        hC.obj (gC.obj (fC.obj X)) :=
    fun X =>
      (NatIso.mapHomologicalComplex
          (modulePullbackTwoIso
            (RingedToposMorphism.associator f g h)) c).app X ≪≫
        (Functor.mapHomologicalComplexCompIso
          (modulePullbackCompIso f (g.comp h)).symm c).symm.app X ≪≫
        (Functor.mapHomologicalComplexCompIso
          (modulePullbackCompIso g h).symm c).symm.app (fC.obj X)
  let τ : ∀ X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ,
      FfghL.obj (qR.obj X) ≅ F₂.obj (qR.obj X) :=
    fun X => DerivedCategory.Qh.mapIso (qU.mapIso (ordIso X))
  refine derivedPullback_iso_eq_of_counit (F₁ := FfghL) (F₂ := F₂) (L₁ := LfghL) (G := Lf ⋙ Lg ⋙ Lh)
    εL _ _ α τ (fun X => ?_) (fun X => ?_)
  · have hNat : (compIso g h).hom.app (Lf.obj (DerivedCategory.Qh.obj (qR.obj X))) ≫
        Lh.map (Lg.map (εf.app (qR.obj X))) =
        Lgh.map (εf.app (qR.obj X)) ≫
          (compIso g h).hom.app (DerivedCategory.Qh.obj (qS.obj (fC.obj X))) :=
      ((compIso g h).hom.naturality (εf.app (qR.obj X))).symm
    have hcgh := compCompat g h (fC.obj X)
    have hcfgh := compCompat f (g.comp h) X
    have hta := twoCompat (RingedToposMorphism.associator f g h) X
    change ((twoIso (RingedToposMorphism.associator f g h)).hom.app _ ≫
        (compIso f (g.comp h)).hom.app _ ≫
        (compIso g h).hom.app (Lf.obj (DerivedCategory.Qh.obj (qR.obj X)))) ≫
        (Lh.map (Lg.map (εf.app (qR.obj X))) ≫
          Lh.map (εg.app (qS.obj (fC.obj X))) ≫
          εh.app (qT.obj (gC.obj (fC.obj X)))) =
      εL.app (qR.obj X) ≫ DerivedCategory.Qh.map (qU.map (ordIso X).hom)
    calc
      _ = (twoIso (RingedToposMorphism.associator f g h)).hom.app _ ≫
          (compIso f (g.comp h)).hom.app _ ≫
          ((compIso g h).hom.app (Lf.obj (DerivedCategory.Qh.obj (qR.obj X))) ≫
            Lh.map (Lg.map (εf.app (qR.obj X)))) ≫
          Lh.map (εg.app (qS.obj (fC.obj X))) ≫
          εh.app (qT.obj (gC.obj (fC.obj X))) := by
        simp only [Category.assoc]
      _ = (twoIso (RingedToposMorphism.associator f g h)).hom.app _ ≫
          (compIso f (g.comp h)).hom.app _ ≫
          Lgh.map (εf.app (qR.obj X)) ≫
          ((compIso g h).hom.app (DerivedCategory.Qh.obj (qS.obj (fC.obj X))) ≫
            Lh.map (εg.app (qS.obj (fC.obj X))) ≫
            εh.app (qT.obj (gC.obj (fC.obj X)))) := by
        rw [hNat]; simp only [Category.assoc]
      _ = (twoIso (RingedToposMorphism.associator f g h)).hom.app _ ≫
          ((compIso f (g.comp h)).hom.app _ ≫
            Lgh.map (εf.app (qR.obj X)) ≫
            εgh.app (qS.obj (fC.obj X))) ≫
          DerivedCategory.Qh.map (qU.map
            ((Functor.mapHomologicalComplexCompIso
              (modulePullbackCompIso g h).symm c).inv.app (fC.obj X))) := by
        rw [hcgh]; simp only [Category.assoc]; rfl
      _ = ((twoIso (RingedToposMorphism.associator f g h)).hom.app _ ≫
            εR.app (qR.obj X)) ≫
          DerivedCategory.Qh.map (qU.map
            ((Functor.mapHomologicalComplexCompIso
              (modulePullbackCompIso f (g.comp h)).symm c).inv.app X)) ≫
          DerivedCategory.Qh.map (qU.map
            ((Functor.mapHomologicalComplexCompIso
              (modulePullbackCompIso g h).symm c).inv.app (fC.obj X))) := by
        rw [hcfgh]; simp only [Category.assoc]; rfl
      _ = εL.app (qR.obj X) ≫
          DerivedCategory.Qh.map (qU.map
            ((NatIso.mapHomologicalComplex
              (modulePullbackTwoIso
                (RingedToposMorphism.associator f g h)) c).hom.app X)) ≫
          DerivedCategory.Qh.map (qU.map
            ((Functor.mapHomologicalComplexCompIso
              (modulePullbackCompIso f (g.comp h)).symm c).inv.app X)) ≫
          DerivedCategory.Qh.map (qU.map
            ((Functor.mapHomologicalComplexCompIso
              (modulePullbackCompIso g h).symm c).inv.app (fC.obj X))) := by
        rw [hta]; simp only [Category.assoc]; rfl
      _ = εL.app (qR.obj X) ≫ DerivedCategory.Qh.map (qU.map (ordIso X).hom) := by
        simp only [← Functor.map_comp]
        rfl
  · have hcfg := compCompat f g X
    have hcfgh := compCompat (f.comp g) h X
    have hNatH : Lh.map (DerivedCategory.Qh.map (qT.map
        ((Functor.mapHomologicalComplexCompIso
          (modulePullbackCompIso f g).symm c).inv.app X))) ≫
        εh.app (qT.obj (gC.obj (fC.obj X))) =
        εh.app (qT.obj (((modulePullback R T (f.comp g)).mapHomologicalComplex c).obj X)) ≫
          DerivedCategory.Qh.map (qU.map (hC.map
            ((Functor.mapHomologicalComplexCompIso
              (modulePullbackCompIso f g).symm c).inv.app X))) :=
      εh.naturality (qT.map
        ((Functor.mapHomologicalComplexCompIso
          (modulePullbackCompIso f g).symm c).inv.app X))
    have hord :
        (Functor.mapHomologicalComplexCompIso
            (modulePullbackCompIso (f.comp g) h).symm c).inv.app X ≫
          hC.map ((Functor.mapHomologicalComplexCompIso
            (modulePullbackCompIso f g).symm c).inv.app X) =
        (ordIso X).hom := by
      have hA := modulePullback_coherence.2.2.1 f g h
      apply HomologicalComplex.hom_ext
      intro n
      have hAn := congrArg (fun e => e.hom.app (X.X n)) hA
      dsimp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
        Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
        Functor.associator_hom_app] at hAn
      rw [Category.comp_id] at hAn
      exact hAn.symm
    change ((compIso (f.comp g) h).hom.app _ ≫
        Lh.map ((compIso f g).hom.app (DerivedCategory.Qh.obj (qR.obj X))) ≫ 𝟙 _) ≫
        (Lh.map (Lg.map (εf.app (qR.obj X))) ≫
          Lh.map (εg.app (qS.obj (fC.obj X))) ≫
          εh.app (qT.obj (gC.obj (fC.obj X)))) =
      εL.app (qR.obj X) ≫ DerivedCategory.Qh.map (qU.map (ordIso X).hom)
    calc
      _ = (compIso (f.comp g) h).hom.app _ ≫
          Lh.map ((compIso f g).hom.app (DerivedCategory.Qh.obj (qR.obj X)) ≫
            Lg.map (εf.app (qR.obj X)) ≫
            εg.app (qS.obj (fC.obj X))) ≫
          εh.app (qT.obj (gC.obj (fC.obj X))) := by
        simp only [Category.comp_id, Functor.map_comp, Category.assoc]
      _ = (compIso (f.comp g) h).hom.app _ ≫
          Lh.map (εfg.app (qR.obj X)) ≫
          (Lh.map (DerivedCategory.Qh.map (qT.map
            ((Functor.mapHomologicalComplexCompIso
              (modulePullbackCompIso f g).symm c).inv.app X))) ≫
            εh.app (qT.obj (gC.obj (fC.obj X)))) := by
        rw [hcfg, Functor.map_comp]; simp only [Category.assoc]; rfl
      _ = ((compIso (f.comp g) h).hom.app _ ≫
            Lh.map (εfg.app (qR.obj X)) ≫
            εh.app (qT.obj (((modulePullback R T (f.comp g)).mapHomologicalComplex c).obj X))) ≫
          DerivedCategory.Qh.map (qU.map (hC.map
            ((Functor.mapHomologicalComplexCompIso
              (modulePullbackCompIso f g).symm c).inv.app X))) := by
        rw [hNatH]; simp only [Category.assoc]
      _ = εL.app (qR.obj X) ≫
          DerivedCategory.Qh.map (qU.map
            ((Functor.mapHomologicalComplexCompIso
              (modulePullbackCompIso (f.comp g) h).symm c).inv.app X ≫
            hC.map ((Functor.mapHomologicalComplexCompIso
              (modulePullbackCompIso f g).symm c).inv.app X))) := by
        rw [hcfgh]; simp only [Functor.map_comp, Category.assoc]; rfl
      _ = εL.app (qR.obj X) ≫ DerivedCategory.Qh.map (qU.map (ordIso X).hom) := by
        rw [hord]

/-- Left and right unit coherence for derived pullback comparison isomorphisms follow from
counit compatibility with the ordinary module-pullback comparisons of `modulePullback_coherence`. -/
theorem derivedPullback_units_of_compat
    (idIso : ∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
      [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
      [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
      (R : Sheaf J CommRingCat.{w}) [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
      [(modulePullback R R (RingedToposMorphism.id R)).Additive]
      [Functor.HasLeftDerivedFunctor
        ((modulePullback R R (RingedToposMorphism.id R)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))],
      (Functor.totalLeftDerived
          ((modulePullback R R (RingedToposMorphism.id R)).mapHomotopyCategory
              (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))) ≅ 𝟭 _)
    (compIso : ∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
      [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
      [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
      {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
      [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
      [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
      {B : Type w} [Category.{w} B] {H : GrothendieckTopology B}
      [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
      [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
      {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
      {T : Sheaf H CommRingCat.{w}}
      (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
      [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
      [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
      [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
      [(modulePullback R S f).Additive]
      [Functor.HasLeftDerivedFunctor
        ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
      [(modulePullback S T g).Additive]
      [Functor.HasLeftDerivedFunctor
        ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
      [(modulePullback R T (RingedToposMorphism.comp f g)).Additive]
      [Functor.HasLeftDerivedFunctor
        ((modulePullback R T (RingedToposMorphism.comp f g)).mapHomotopyCategory
            (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))],
      (Functor.totalLeftDerived
          ((modulePullback R T (RingedToposMorphism.comp f g)).mapHomotopyCategory
              (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))) ≅
        (Functor.totalLeftDerived
            ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))) ⋙
        (Functor.totalLeftDerived
            ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))))
    (twoIso : ∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
      [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
      [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
      {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
      [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
      [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
      {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
      {f f' : RingedToposMorphism R S}
      [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
      [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
      [(modulePullback R S f).Additive]
      [Functor.HasLeftDerivedFunctor
        ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
      [(modulePullback R S f').Additive]
      [Functor.HasLeftDerivedFunctor
        ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
      (_ : RingedToposMorphism.Iso f f'),
      (Functor.totalLeftDerived
          ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))) ≅
        (Functor.totalLeftDerived
            ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))))
    (idCompat : ∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
      [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
      [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
      (R : Sheaf J CommRingCat.{w}) [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
      [(modulePullback R R (RingedToposMorphism.id R)).Additive]
      [Functor.HasLeftDerivedFunctor
        ((modulePullback R R (RingedToposMorphism.id R)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
      (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ),
      (Functor.totalLeftDerivedCounit
          ((modulePullback R R (RingedToposMorphism.id R)).mapHomotopyCategory
              (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
          ((HomotopyCategory.quotient _ _).obj X) ≫
        DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map
          ((NatIso.mapHomologicalComplex (modulePullbackIdIso R)
            (ComplexShape.up ℤ)).hom.app X ≫
            (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ)).hom.app X)) =
        (idIso R).hom.app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj X)))
    (compCompat : ∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
      [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
      [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
      {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
      [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
      [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
      {B : Type w} [Category.{w} B] {H : GrothendieckTopology B}
      [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
      [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
      {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
      {T : Sheaf H CommRingCat.{w}}
      (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
      [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
      [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
      [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
      [(modulePullback R S f).Additive]
      [Functor.HasLeftDerivedFunctor
        ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
      [(modulePullback S T g).Additive]
      [Functor.HasLeftDerivedFunctor
        ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
      [(modulePullback R T (RingedToposMorphism.comp f g)).Additive]
      [Functor.HasLeftDerivedFunctor
        ((modulePullback R T (RingedToposMorphism.comp f g)).mapHomotopyCategory
            (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
      (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ),
      (compIso f g).hom.app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj X)) ≫
        (Functor.totalLeftDerived
            ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).map
          ((Functor.totalLeftDerivedCounit
              ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
                DerivedCategory.Qh)
              DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
            ((HomotopyCategory.quotient _ _).obj X)) ≫
        (Functor.totalLeftDerivedCounit
          ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
          ((HomotopyCategory.quotient _ _).obj
            (((modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)) =
      (Functor.totalLeftDerivedCounit
          ((modulePullback R T (RingedToposMorphism.comp f g)).mapHomotopyCategory
              (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
          ((HomotopyCategory.quotient _ _).obj X) ≫
        DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map
          ((Functor.mapHomologicalComplexCompIso
            (modulePullbackCompIso f g).symm
            (ComplexShape.up ℤ)).inv.app X)))
    (twoCompat : ∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
      [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
      [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
      {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
      [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
      [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
      {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
      {f f' : RingedToposMorphism R S}
      [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
      [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
      [(modulePullback R S f).Additive]
      [Functor.HasLeftDerivedFunctor
        ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
      [(modulePullback R S f').Additive]
      [Functor.HasLeftDerivedFunctor
        ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
      (a : RingedToposMorphism.Iso f f')
      (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ),
      (twoIso a).hom.app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj X)) ≫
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
            (ComplexShape.up ℤ)).hom.app X)))
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (f : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [(modulePullback R S f).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R R (RingedToposMorphism.id R)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R R (RingedToposMorphism.id R)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback S S (RingedToposMorphism.id S)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback S S (RingedToposMorphism.id S)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R S (RingedToposMorphism.comp (RingedToposMorphism.id R) f)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R S
          (RingedToposMorphism.comp (RingedToposMorphism.id R) f)).mapHomotopyCategory
          (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R S (RingedToposMorphism.comp f (RingedToposMorphism.id S))).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R S
          (RingedToposMorphism.comp f (RingedToposMorphism.id S))).mapHomotopyCategory
          (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))] :
    compIso (RingedToposMorphism.id R) f ≪≫
        Functor.isoWhiskerRight (idIso R) _ ≪≫
        Functor.leftUnitor _ =
      twoIso (RingedToposMorphism.leftUnitor f) ∧
    compIso f (RingedToposMorphism.id S) ≪≫
        Functor.isoWhiskerLeft _ (idIso S) ≪≫
        Functor.rightUnitor _ =
      twoIso (RingedToposMorphism.rightUnitor f) := by
  let c := ComplexShape.up ℤ
  let qR := HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R)) c
  let qS := HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S)) c
  let WR := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) c
  let WS := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) c
  let Ff := (modulePullback R S f).mapHomotopyCategory c ⋙ DerivedCategory.Qh
  let FidR := (modulePullback R R (RingedToposMorphism.id R)).mapHomotopyCategory c ⋙ DerivedCategory.Qh
  let FidS := (modulePullback S S (RingedToposMorphism.id S)).mapHomotopyCategory c ⋙ DerivedCategory.Qh
  let FL := (modulePullback R S ((RingedToposMorphism.id R).comp f)).mapHomotopyCategory c ⋙ DerivedCategory.Qh
  let FR := (modulePullback R S (f.comp (RingedToposMorphism.id S))).mapHomotopyCategory c ⋙ DerivedCategory.Qh
  let Lf := Functor.totalLeftDerived Ff DerivedCategory.Qh WR
  let LidS := Functor.totalLeftDerived FidS DerivedCategory.Qh WS
  let LL := Functor.totalLeftDerived FL DerivedCategory.Qh WR
  let LR := Functor.totalLeftDerived FR DerivedCategory.Qh WR
  let εf := Functor.totalLeftDerivedCounit Ff DerivedCategory.Qh WR
  let εL := Functor.totalLeftDerivedCounit FL DerivedCategory.Qh WR
  let εR := Functor.totalLeftDerivedCounit FR DerivedCategory.Qh WR
  let fC := (modulePullback R S f).mapHomologicalComplex c
  constructor
  · let α : ∀ X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ,
        Lf.obj (DerivedCategory.Qh.obj (qR.obj X)) ⟶ Ff.obj (qR.obj X) :=
      fun X => εf.app (qR.obj X)
    let τ : ∀ X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ,
        FL.obj (qR.obj X) ≅ Ff.obj (qR.obj X) :=
      fun X => DerivedCategory.Qh.mapIso (qS.mapIso
        ((NatIso.mapHomologicalComplex
          (modulePullbackTwoIso
            (RingedToposMorphism.leftUnitor f)) c).app X))
    refine derivedPullback_iso_eq_of_counit (F₁ := FL) (F₂ := Ff) (L₁ := LL) (G := Lf)
      εL _ _ α τ (fun X => ?_) (fun X => twoCompat (RingedToposMorphism.leftUnitor f) X)
    let idMapX :=
      (NatIso.mapHomologicalComplex (modulePullbackIdIso R) c).hom.app X ≫
        (Functor.mapHomologicalComplexIdIso _ c).hom.app X
    have hid := idCompat R X
    have hcf := compCompat (RingedToposMorphism.id R) f X
    have hNatF : Lf.map (DerivedCategory.Qh.map (qR.map idMapX)) ≫ εf.app (qR.obj X) =
        εf.app (qR.obj (((modulePullback R R (RingedToposMorphism.id R)).mapHomologicalComplex c).obj X)) ≫
          DerivedCategory.Qh.map (qS.map (fC.map idMapX)) :=
      εf.naturality (qR.map idMapX)
    have hord :
        (Functor.mapHomologicalComplexCompIso
            (modulePullbackCompIso (RingedToposMorphism.id R) f).symm c).inv.app X ≫
          fC.map idMapX =
        (NatIso.mapHomologicalComplex
            (modulePullbackTwoIso
              (RingedToposMorphism.leftUnitor f)) c).hom.app X := by
      have hU := (modulePullback_coherence.2.2.2.1 f).1
      apply HomologicalComplex.hom_ext
      intro n
      have hUn := congrArg (fun e => e.hom.app (X.X n)) hU
      dsimp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
        Functor.whiskerRight_app, Functor.leftUnitor_hom_app, Functor.comp_obj,
        Functor.id_obj] at hUn
      rw (config := { transparency := .default }) [Category.comp_id] at hUn
      change (modulePullbackCompIso (RingedToposMorphism.id R) f).hom.app (X.X n) ≫
          (modulePullback R S f).map
            ((modulePullbackIdIso R).hom.app (X.X n) ≫ 𝟙 _) = _
      rw [Category.comp_id]
      exact hUn
    change ((compIso (RingedToposMorphism.id R) f).hom.app _ ≫
        Lf.map ((idIso R).hom.app (DerivedCategory.Qh.obj (qR.obj X))) ≫ 𝟙 _) ≫
        εf.app (qR.obj X) =
      εL.app (qR.obj X) ≫ DerivedCategory.Qh.map (qS.map
        ((NatIso.mapHomologicalComplex
          (modulePullbackTwoIso
            (RingedToposMorphism.leftUnitor f)) c).hom.app X))
    calc
      _ = (compIso (RingedToposMorphism.id R) f).hom.app _ ≫
          Lf.map ((Functor.totalLeftDerivedCounit FidR DerivedCategory.Qh WR).app (qR.obj X)) ≫
          (Lf.map (DerivedCategory.Qh.map (qR.map idMapX)) ≫ εf.app (qR.obj X)) := by
        rw [Category.comp_id, ← hid, Functor.map_comp]; simp only [Category.assoc]; rfl
      _ = ((compIso (RingedToposMorphism.id R) f).hom.app _ ≫
            Lf.map ((Functor.totalLeftDerivedCounit FidR DerivedCategory.Qh WR).app (qR.obj X)) ≫
            εf.app (qR.obj (((modulePullback R R (RingedToposMorphism.id R)).mapHomologicalComplex c).obj X))) ≫
          DerivedCategory.Qh.map (qS.map (fC.map idMapX)) := by
        rw [hNatF]; simp only [Category.assoc]
      _ = εL.app (qR.obj X) ≫
          DerivedCategory.Qh.map (qS.map
            ((Functor.mapHomologicalComplexCompIso
              (modulePullbackCompIso (RingedToposMorphism.id R) f).symm c).inv.app X ≫
            fC.map idMapX)) := by
        rw [hcf]; simp only [Functor.map_comp, Category.assoc]; rfl
      _ = _ := by rw [hord]
  · let α : ∀ X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ,
        Lf.obj (DerivedCategory.Qh.obj (qR.obj X)) ⟶ Ff.obj (qR.obj X) :=
      fun X => εf.app (qR.obj X)
    let τ : ∀ X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ,
        FR.obj (qR.obj X) ≅ Ff.obj (qR.obj X) :=
      fun X => DerivedCategory.Qh.mapIso (qS.mapIso
        ((NatIso.mapHomologicalComplex
          (modulePullbackTwoIso
            (RingedToposMorphism.rightUnitor f)) c).app X))
    refine derivedPullback_iso_eq_of_counit (F₁ := FR) (F₂ := Ff) (L₁ := LR) (G := Lf)
      εR _ _ α τ (fun X => ?_) (fun X => twoCompat (RingedToposMorphism.rightUnitor f) X)
    have hNatId : (idIso S).hom.app (Lf.obj (DerivedCategory.Qh.obj (qR.obj X))) ≫
        εf.app (qR.obj X) =
        LidS.map (εf.app (qR.obj X)) ≫
          (idIso S).hom.app (DerivedCategory.Qh.obj (qS.obj (fC.obj X))) :=
      ((idIso S).hom.naturality (εf.app (qR.obj X))).symm
    have hid := idCompat S (fC.obj X)
    have hcf := compCompat f (RingedToposMorphism.id S) X
    have hord :
        (Functor.mapHomologicalComplexCompIso
            (modulePullbackCompIso f (RingedToposMorphism.id S)).symm c).inv.app X ≫
          ((NatIso.mapHomologicalComplex (modulePullbackIdIso S) c).hom.app (fC.obj X) ≫
            (Functor.mapHomologicalComplexIdIso _ c).hom.app (fC.obj X)) =
        (NatIso.mapHomologicalComplex
            (modulePullbackTwoIso
              (RingedToposMorphism.rightUnitor f)) c).hom.app X := by
      have hU := (modulePullback_coherence.2.2.2.1 f).2
      apply HomologicalComplex.hom_ext
      intro n
      have hUn := congrArg (fun e => e.hom.app (X.X n)) hU
      dsimp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
        Functor.whiskerLeft_app, Functor.rightUnitor_hom_app, Functor.comp_obj,
        Functor.id_obj] at hUn
      rw (config := { transparency := .default }) [Category.comp_id] at hUn
      change (modulePullbackCompIso f (RingedToposMorphism.id S)).hom.app (X.X n) ≫
          ((modulePullbackIdIso S).hom.app ((modulePullback R S f).obj (X.X n)) ≫ 𝟙 _) = _
      rw [Category.comp_id]
      exact hUn
    change ((compIso f (RingedToposMorphism.id S)).hom.app _ ≫
        (idIso S).hom.app (Lf.obj (DerivedCategory.Qh.obj (qR.obj X))) ≫ 𝟙 _) ≫
        εf.app (qR.obj X) =
      εR.app (qR.obj X) ≫ DerivedCategory.Qh.map (qS.map
        ((NatIso.mapHomologicalComplex
          (modulePullbackTwoIso
            (RingedToposMorphism.rightUnitor f)) c).hom.app X))
    calc
      _ = (compIso f (RingedToposMorphism.id S)).hom.app _ ≫
          ((idIso S).hom.app (Lf.obj (DerivedCategory.Qh.obj (qR.obj X))) ≫
            εf.app (qR.obj X)) := by
        simp only [Category.comp_id, Category.assoc]
      _ = ((compIso f (RingedToposMorphism.id S)).hom.app _ ≫
            LidS.map (εf.app (qR.obj X)) ≫
            (Functor.totalLeftDerivedCounit FidS DerivedCategory.Qh WS).app (qS.obj (fC.obj X))) ≫
          DerivedCategory.Qh.map (qS.map
            ((NatIso.mapHomologicalComplex (modulePullbackIdIso S) c).hom.app (fC.obj X) ≫
              (Functor.mapHomologicalComplexIdIso _ c).hom.app (fC.obj X))) := by
        rw [hNatId, ← hid]; simp only [Category.assoc]; rfl
      _ = εR.app (qR.obj X) ≫
          DerivedCategory.Qh.map (qS.map
            ((Functor.mapHomologicalComplexCompIso
              (modulePullbackCompIso f (RingedToposMorphism.id S)).symm c).inv.app X ≫
            ((NatIso.mapHomologicalComplex (modulePullbackIdIso S) c).hom.app (fC.obj X) ≫
              (Functor.mapHomologicalComplexIdIso _ c).hom.app (fC.obj X)))) := by
        rw [hcf]; simp only [Functor.map_comp, Category.assoc]; rfl
      _ = _ := by rw [hord]


end CategoryTheory.Sheaf
