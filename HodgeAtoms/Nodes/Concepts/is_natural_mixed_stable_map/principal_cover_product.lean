module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_cover
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
import HodgeAtoms.Nodes.«def».stack_layer.torsor_classifying_comparison
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom

public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe u

/-- Transport a Cartesian square across an equivalence of its apex over a scheme,
retaining a witness for the commutation cell. -/
theorem isTwoCartesianWithCell_of_apex_equivalence
    {A A' B D : StackInGroupoids.{u}} {C : Scheme.{u}}
    {top : StackInGroupoids.Hom A B} {left : StackInGroupoids.Hom A (schemeStack C)}
    {right : StackInGroupoids.Hom B D} {bottom : StackInGroupoids.Hom (schemeStack C) D}
    (h : IsTwoCartesian top left right bottom)
    (e : StackInGroupoids.Hom A' A) (he : ∀ V : Scheme.{u}ᵒᵖ, (e.app ⟨V⟩).toFunctor.IsEquivalence)
    (l : StackInGroupoids.Hom A' (schemeStack C))
    (i : Pseudofunctor.StrongTrans.Modification (e.vcomp left) l) :
    ∃ (p : StackInGroupoids.Hom A' B)
      (c : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := A'.toSchPseudofunctor) (G := D.toSchPseudofunctor))
        (p.vcomp right) (l.vcomp bottom)), IsTwoCartesianWithCell right bottom p l c := by
  have hl : e.vcomp left = l := by
    apply strongTrans_eq_of_pt
    intro V x
    exact hom_eq (yoneda.obj C) ((i.app ⟨op V⟩).toNatTrans.app x)
  let idC : StackInGroupoids.Hom (schemeStack C) (schemeStack C) :=
    Pseudofunctor.StrongTrans.id _
  have hid : idC.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro V
    exact Functor.IsEquivalence.mk' (𝟭 _) (Iso.refl _) (Iso.refl _)
  have he' : e.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff e).mpr (fun V => he (op V))
  have ha : IsTwoCartesian e l left idC := by
    rw [← hl]
    refine isTwoCartesian_of_isFiberwiseEquiv he' hid
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (e.vcomp left)).inv.as ?_
    intro V
    rw [← Pseudofunctor.StrongTrans.isoApp_inv]
    infer_instance
  have hp : IsTwoCartesian (e.vcomp top) l right (idC.vcomp bottom) :=
    isTwoCartesian_paste_left h ha rfl rfl
  have hs := isTwoCartesian_of_iso_bottom
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) bottom) hp
  obtain ⟨⟨a, b, d, apex, fst, snd, cell, heq⟩, h₁, h₂, h₃⟩ := hs
  dsimp only at h₁ h₂ h₃
  subst h₁
  cases eq_of_heq h₂
  cases eq_of_heq h₃
  exact ⟨_, cell, IsTwoCartesianWithCell.of_square
    ⟨a, b, d, _, _, _, cell, heq⟩ rfl HEq.rfl HEq.rfl HEq.rfl⟩

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The product description of the principal cover works for any split
torus rank and any homomorphism defining the action. -/
theorem principalCover_stableMap_product_square_of_action
    (Y : SmoothProjectiveComplexVariety) (H₀ : Grp (Over S)) [ModObj H₀.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hT : IsSplitTorusOver H₀) {r₀ : ℕ} (ρ₀ : (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r₀))) ⟶ H₀)
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r₀ v d) :
    let M := stableMapEquivariantChowStack Y H₀ hT n β ρ₀
    let q := stackActionQuotientForget (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r₀))) M.stack M.action
    let U := a.pair.torsorObject.E
    let P := (a.principalCover q).X
    let bSnd : StackInGroupoids.Hom P (schemeStack U.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0}
        (StackOver.twoFibreProductSnd q a.classifying).left
        (schemeStackMap a.pair.torsorObject.π.left)
    ∃ (p : StackInGroupoids.Hom P (stableMapDMRealization Y n β).X)
      (e : (p ≫ (stableMapDMRealization Y n β).toBase :
        P.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅
        bSnd ≫ schemeStackMap U.hom),
      IsTwoCartesianWithCell (stableMapDMRealization Y n β).toBase (schemeStackMap U.hom)
        p bSnd e := by
  intro M q U P bSnd
  let MR := stableMapDMRealization Y n β
  obtain ⟨k, t, hunit, ht⟩ := stackActionQuotient_unit_isTwoCartesian (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r₀))) M.stack M.action
  obtain ⟨Λ⟩ := torsor_classifyingMap_total_iso (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r₀))) a.pair.torsorObject
    a.classifying.left a.classifies t ht
  have hE := (stackTwoFibreProductCartesianCell q.left a.classifying.left).1
  have hL := (stackTwoFibreProductCartesianCell
    (StackOver.twoFibreProductSnd q a.classifying).left
    (schemeStackMap a.pair.torsorObject.π.left)).1
  have hR := (stackTwoFibreProductCartesianCell MR.toBase (schemeStackMap U.hom)).1
  have hL' := isTwoCartesian_of_iso_bottom Λ (isTwoCartesian_paste_left hE hL rfl rfl)
  have hR' := isTwoCartesian_paste_left hunit hR rfl rfl
  obtain ⟨eEq, heEq, ⟨iMod, -⟩, -⟩ := exists_apex_equivalence_both_edges hL' hR'
  exact isTwoCartesianWithCell_of_apex_equivalence hR eEq heEq bSnd iMod

/-- The principal cover of the mixed stable-map stack sits in a 2-Cartesian square identifying it
with the 2-fibre product of the stable-map DM stack and the good-pair torsor total space over
`Spec ℂ`. -/
theorem principalCover_stableMap_product_square
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hT : IsSplitTorusOver T) {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 v d) :
    let M := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let q := stackActionQuotientForget T M.stack M.action
    let U := a.pair.torsorObject.E
    let P := (a.principalCover q).X
    let bSnd : StackInGroupoids.Hom P (schemeStack U.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0}
        (StackOver.twoFibreProductSnd q a.classifying).left
        (schemeStackMap a.pair.torsorObject.π.left)
    ∃ (p : StackInGroupoids.Hom P (stableMapDMRealization Y n β).X)
      (e : (p ≫ (stableMapDMRealization Y n β).toBase :
        P.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅
        bSnd ≫ schemeStackMap U.hom),
      IsTwoCartesianWithCell (stableMapDMRealization Y n β).toBase (schemeStackMap U.hom)
        p bSnd e := by
  exact principalCover_stableMap_product_square_of_action Y T n β hT (𝟙 T) a

end HodgeAtoms.Stack
