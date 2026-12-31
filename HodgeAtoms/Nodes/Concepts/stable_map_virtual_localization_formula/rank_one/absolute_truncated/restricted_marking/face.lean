module

public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.restricted_marking.cube
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws

/-!
# One face of a restricted marking
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b


/-- The derived pullback square of the inverse 2-cell is inverse to that of the 2-cell. -/
theorem dmDerivedPullbackSquareOfTwoCell_hom_symm_app {W U V X : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom U X) (a : StackInGroupoids.Hom W U)
    (p : StackInGroupoids.Hom V X) (b : StackInGroupoids.Hom W V)
    (c : Cell(W, X; a.vcomp q, b.vcomp p))
    (hX : IsDeligneMumford X) (hU : IsDeligneMumford U)
    (hV : IsDeligneMumford V) (hW : IsDeligneMumford W)
    (K : DerivedCategory (DifferentialStackModules X)) :
    (dmDerivedPullbackSquareOfTwoCell q a p b c hX hU hV hW).hom.app K ≫
      (dmDerivedPullbackSquareOfTwoCell p b q a c.symm hX hV hU hW).hom.app K = 𝟙 _ := by
  have h : (dmEtaleDerivedTwoMorphism hX hW c).hom.app K ≫
      (dmEtaleDerivedTwoMorphism hX hW c.symm).hom.app K = 𝟙 _ := by
    rw [← dmEtaleDerivedTwoMorphism_trans_app, Iso.self_symm_id, dmEtaleDerivedTwoMorphism_refl_app]
  rw [dmDerivedPullbackSquareOfTwoCell_hom_app, dmDerivedPullbackSquareOfTwoCell_hom_app]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [reassoc_of% h, Iso.inv_hom_id_app]

private theorem face_formal' {C : Type*} [Category C] {A₀ A₁ A₂ A₃ A₄ A₅ A₆ B₁ B₂ : C}
    {m : A₀ ⟶ A₁} {j : A₁ ⟶ A₂} {c : A₂ ⟶ A₃} {s : A₃ ⟶ A₄} {b : A₄ ⟶ A₅} {τ : A₅ ⟶ A₆}
    {e : A₃ ⟶ A₂} {d' : A₂ ⟶ B₂} {k : B₂ ⟶ A₆} {d : A₁ ⟶ B₁} {rj : B₁ ⟶ B₂}
    (cube : s ≫ b ≫ τ = e ≫ d' ≫ k) (inv : c ≫ e = 𝟙 _) (nat : j ≫ d' = d ≫ rj) :
    ((m ≫ j ≫ c) ≫ s) ≫ b ≫ τ = (m ≫ d) ≫ rj ≫ k := by
  simp only [Category.assoc]
  rw [cube, reassoc_of% inv, reassoc_of% nat]

/-- One face of the overlap of the source cover: the marking obtained from a marking `j` of the target
cover is, after the comparisons of the cube, the pullback of the corresponding face of `j`. -/
theorem restrictedMarking_face {R' P' W' R Z P W X : StackInGroupoids.{u}}
    {a' : StackInGroupoids.Hom R' P'} {t' : StackInGroupoids.Hom R' W'} {r : StackInGroupoids.Hom R' R}
    {p' : StackInGroupoids.Hom P' Z} {κ : StackInGroupoids.Hom P' P}
    {s' : StackInGroupoids.Hom W' Z} {h : StackInGroupoids.Hom W' W}
    {a : StackInGroupoids.Hom R P} {t : StackInGroupoids.Hom R W}
    {i : StackInGroupoids.Hom Z X} {p : StackInGroupoids.Hom P X} {s : StackInGroupoids.Hom W X}
    (c' : Cell(R', Z; a'.vcomp p', t'.vcomp s')) (c : Cell(R, X; a.vcomp p, t.vcomp s))
    (β : Cell(W', X; s'.vcomp i, h.vcomp s)) (e : Cell(P', X; κ.vcomp p, p'.vcomp i))
    (d : Cell(R', P; a'.vcomp κ, r.vcomp a)) (τ : Cell(R', W; t'.vcomp h, r.vcomp t))
    (hc : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c' i ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) t' s' i ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) t' β ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) t' h s).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) τ s ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) r t s =
      Bicategory.associator (B := SchPseudofunctor.{u}) a' p' i ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a' e.symm ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) a' κ p).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) d p ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) r a p ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r c)
    (hR' : IsDeligneMumford R') (hP' : IsDeligneMumford P') (hW' : IsDeligneMumford W')
    (hR : IsDeligneMumford R) (hZ : IsDeligneMumford Z) (hP : IsDeligneMumford P)
    (hW : IsDeligneMumford W) (hX : IsDeligneMumford X)
    (K : DerivedCategory (DifferentialStackModules X))
    {D : DerivedCategory (DifferentialStackModules P')} {N : DerivedCategory (DifferentialStackModules P)}
    (m : D ≅ (dmStackDerivedPullback κ hP hP').obj N) (j : N ≅ (dmStackDerivedPullback p hX hP).obj K) :
    ((dmStackDerivedPullback a' hP' hR').mapIso (m ≪≫ (dmStackDerivedPullback κ hP hP').mapIso j ≪≫
          (dmDerivedPullbackSquareOfTwoCell p κ i p' e hX hP hZ hP').app K) ≪≫
        (dmDerivedPullbackSquareOfTwoCell p' a' s' t' c' hZ hP' hW' hR').app
          ((dmStackDerivedPullback i hX hZ).obj K)).hom ≫
      (dmStackDerivedPullback t' hW' hR').map
        ((dmDerivedPullbackSquareOfTwoCell i s' s h β hX hZ hW hW').hom.app K) ≫
      (dmDerivedPullbackSquareOfTwoCell h t' t r τ hW hW' hR hR').hom.app
        ((dmStackDerivedPullback s hX hW).obj K) =
    ((dmStackDerivedPullback a' hP' hR').map m.hom ≫
        (dmDerivedPullbackSquareOfTwoCell κ a' a r d hP hP' hR hR').hom.app N) ≫
      (dmStackDerivedPullback r hR hR').map
        ((dmStackDerivedPullback a hP hR).mapIso j ≪≫
          (dmDerivedPullbackSquareOfTwoCell p a s t c hX hP hW hR).app K).hom := by
  have cube := dmDerivedPullbackSquare_cube c' c β e.symm d τ hc hR' hP' hW' hR hZ hP hW hX K
  have inv := (Functor.map_comp (dmStackDerivedPullback a' hP' hR') _ _).symm.trans
    ((congrArg (dmStackDerivedPullback a' hP' hR').map
      (dmDerivedPullbackSquareOfTwoCell_hom_symm_app p κ i p' e hX hP hZ hP' K)).trans
      (CategoryTheory.Functor.map_id _ _))
  have nat := (dmDerivedPullbackSquareOfTwoCell κ a' a r d hP hP' hR hR').hom.naturality j.hom
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Functor.map_comp]
  exact face_formal' cube inv nat

end HodgeAtoms
