module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.cotangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.paste_unit_compat

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] HasDerivedCategory.standard _root_.Child1
set_option backward.isDefEq.respectTransparency false
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- Pasting the two cotangent squares horizontally or vertically
gives the same map after transport along the derived pullback comparison. -/
theorem cotangentDescent_baseChange_paste
    {U M : StackInGroupoids.{0}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    {B C : StackInGroupoids.{0}} (p : StackInGroupoids.Hom M B)
    (q : StackInGroupoids.Hom C B) (p₀ : StackInGroupoids.Hom U C)
    (e₀ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := B.toSchPseudofunctor)) (π.vcomp p) (p₀.vcomp q))
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (P : RelativeDmCotangentPresentation p) (P₀ : RelativeDmCotangentPresentation p₀)
    {T V : StackInGroupoids.{0}} (g : StackInGroupoids.Hom T M)
    (k : StackInGroupoids.Hom V U) (π' : StackInGroupoids.Hom V T)
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := V.toSchPseudofunctor) (G := M.toSchPseudofunctor)) (k.vcomp π) (π'.vcomp g))
    (hT : IsDeligneMumford T) (hV : IsDeligneMumford V)
    (PT : RelativeDmCotangentPresentation (g.vcomp p))
    (PV : RelativeDmCotangentPresentation (k.vcomp p₀)) :
    let K : Der[M] := P.cotangentObject hM hB
    let Lᵤ : Der[U] := P₀.cotangentObject hU hC
    let c := (RelativeDmCotangentDescent hM hU hB hC p p₀ π q e₀ P P₀).val
    let G := dmStackDerivedPullback g hM hT
    let J := dmStackDerivedPullback k hU hV
    let L := dmStackDerivedPullback π' hT hV
    let θ := (dmDerivedPullbackCompIso g π' hM hT hV).symm ≪≫
      (dmEtaleDerivedTwoMorphism hM hV e).symm ≪≫ dmDerivedPullbackCompIso π k hM hU hV
    let c' : L.obj (G.obj K) ⟶ J.obj Lᵤ := θ.hom.app K ≫ J.map c
    let pT := g.vcomp p
    let pV := k.vcomp p₀
    let KT : Der[T] := PT.cotangentObject hT hB
    let LV : Der[V] := PV.cotangentObject hV hC
    let jT : G.obj K ⟶ KT :=
      (@RelativeDmCotangentDescent M B T B hM hT hB hB p pT g
        (𝟙 B.toSchPseudofunctor) (Pseudofunctor.StrongTrans.rightUnitor pT).symm
        P PT _ _).val
    let jV : J.obj Lᵤ ⟶ LV :=
      (@RelativeDmCotangentDescent U C V C hU hV hC hC p₀ pV k
        (𝟙 C.toSchPseudofunctor) (Pseudofunctor.StrongTrans.rightUnitor pV).symm
        P₀ PV _ _).val
    let e' := (Pseudofunctor.StrongTrans.associator π' g p).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) e.symm p ≪≫
      Pseudofunctor.StrongTrans.associator k π p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) k e₀ ≪≫
      (Pseudofunctor.StrongTrans.associator k p₀ q).symm
    let cT : L.obj KT ⟶ LV :=
      (@RelativeDmCotangentDescent T B V C hT hV hB hC pT pV π' q e' PT PV _ _).val
    c' ≫ jV = L.map jT ≫ cT := by
  intro K Lᵤ c G J L θ c' pT pV KT LV jT jV e' cT
  have h₁ := sqPaste hM hT hV hB hB hC (f := p) (f' := pT) (f'' := pV)
    (g := g) (h := 𝟙 B.toSchPseudofunctor) (g' := π') (h' := q)
    (e := (Pseudofunctor.StrongTrans.rightUnitor pT).symm) (e' := e') P PT PV
  have h₂ := sqPaste hM hU hV hB hC hC (f := p) (f' := p₀) (f'' := pV)
    (g := π) (h := q) (e := e₀) (g' := k) (h' := 𝟙 C.toSchPseudofunctor)
    (e' := (Pseudofunctor.StrongTrans.rightUnitor pV).symm) P P₀ PV
  have ht := sqDescTransport hM hV hB hC (f := p) (f' := pV) e
    (Pseudofunctor.StrongTrans.leftUnitor q ≪≫ (Pseudofunctor.StrongTrans.rightUnitor q).symm)
    (cotangent_paste_unit_compat (𝓑 := SchPseudofunctor.{0}) k π π' g p p₀ q e e₀) P PV
  have hcomp := (congrArg ((dmEtaleDerivedTwoMorphism hM hV e).hom.app K ≫ ·)
    h₁.symm).trans (ht.trans h₂)
  apply (cancel_epi ((dmDerivedPullbackCompIso g π' hM hT hV).hom.app K)).mp
  apply (cancel_epi ((dmEtaleDerivedTwoMorphism hM hV e).hom.app K)).mp
  dsimp only [c', θ, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  exact hcomp.symm

end HodgeAtoms.Stack
