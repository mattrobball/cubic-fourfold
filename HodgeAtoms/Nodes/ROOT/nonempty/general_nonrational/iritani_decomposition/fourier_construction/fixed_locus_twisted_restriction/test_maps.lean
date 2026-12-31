module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_stack_map_preimage
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.marked_section_cotangent_line.etale_module_realization_invertible_aux
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Rep(" U ")" => (StackOver.mk (schemeStack (Over.left U)) (schemeStackMap (Over.hom U)) : StackOver S)

/-- A morphism over `S` from the represented scheme `Z` to the represented scheme `P`,
together with a morphism over `S` from the represented scheme `Z` to an algebraic space
`A` over `S`, comes from a morphism of schemes `Z ⟶ P` over `S` and a morphism of
algebraic spaces from `Z` to `A` over `S`. -/
theorem bigJFixed_test_maps (Z P : Over S) {A : Over (AlgSpace.ofScheme.obj S)}
    (ev : StackOver.Hom Rep(Z) Rep(P)) (r : StackOver.Hom Rep(Z) (StackOver.ofAlgSpace A)) :
    ∃ (c : Z ⟶ P) (g : (Over.post AlgSpace.ofScheme).obj Z ⟶ A),
      schemeStackMap c.left = ev.left ∧ HodgeAtoms.Stack.ofPresheafHom g.left.hom = r.left := by
  have hhom : ∀ {W T : Scheme.{0}} (f : W ⟶ T),
      homOfStrongTrans (X := yoneda.obj W) (Y := yoneda.obj T) (schemeStackMap f) =
        yoneda.map f := by
    intro W T f
    rw [schemeStackMap_def]
    ext c x
    rfl
  let c0 : Z.left ⟶ P.left :=
    yoneda.preimage (homOfStrongTrans (X := yoneda.obj Z.left) (Y := yoneda.obj P.left) ev.left)
  have hc0map : yoneda.map c0 =
      homOfStrongTrans (X := yoneda.obj Z.left) (Y := yoneda.obj P.left) ev.left :=
    yoneda.map_preimage _
  have hc0 : c0 ≫ P.hom = Z.hom := by
    have hmap : yoneda.map (c0 ≫ P.hom) = yoneda.map Z.hom := by
      rw [yoneda.map_comp, hc0map, ← hhom P.hom, ← hhom Z.hom]
      calc homOfStrongTrans (X := yoneda.obj Z.left) (Y := yoneda.obj P.left) ev.left ≫
            homOfStrongTrans (X := yoneda.obj P.left) (Y := yoneda.obj S) (schemeStackMap P.hom)
          = homOfStrongTrans (X := yoneda.obj Z.left) (Y := yoneda.obj S)
              (ev.left ≫ schemeStackMap P.hom) :=
            (homOfStrongTrans_functorial.2.1 (X := yoneda.obj Z.left)
              (Y := yoneda.obj P.left) (Z := yoneda.obj S) ev.left
              (schemeStackMap P.hom)).symm
        _ = homOfStrongTrans (X := yoneda.obj Z.left) (Y := yoneda.obj S)
              (schemeStackMap Z.hom) := by
            congr 1
            exact ev.w
    have hpre := congrArg yoneda.preimage hmap
    rwa [yoneda.preimage_map, yoneda.preimage_map] at hpre
  let φ : (AlgSpace.ofScheme.obj Z.left).obj ⟶ A.left.obj :=
    homOfStrongTransAlg (A := AlgSpace.ofScheme.obj Z.left) (B := A.left) r.left
  let φA : AlgSpace.ofScheme.obj Z.left ⟶ A.left := ⟨φ⟩
  have hφA : φA.hom = φ := rfl
  have hpresh : φ ≫ A.hom.hom = yoneda.map Z.hom := by
    have hv := homOfStrongTransAlg_vcomp (A := AlgSpace.ofScheme.obj Z.left)
      (B := A.left) (C := AlgSpace.ofScheme.obj S) r.left
      (HodgeAtoms.Stack.ofPresheafHom A.hom.hom)
    rw [homOfStrongTransAlg_ofPresheafHom] at hv
    have hw : r.left.vcomp (HodgeAtoms.Stack.ofPresheafHom A.hom.hom) =
        schemeStackMap Z.hom := r.w
    have h2 : homOfStrongTransAlg (A := AlgSpace.ofScheme.obj Z.left)
        (B := AlgSpace.ofScheme.obj S) (schemeStackMap Z.hom) = yoneda.map Z.hom := by
      rw [schemeStackMap_def]
      exact homOfStrongTransAlg_ofPresheafHom _
    exact hv.symm.trans ((congrArg
      (homOfStrongTransAlg (A := AlgSpace.ofScheme.obj Z.left)
        (B := AlgSpace.ofScheme.obj S)) hw).trans h2)
  have hg : φA ≫ A.hom = AlgSpace.ofScheme.map Z.hom := by
    have h : (φA ≫ A.hom).hom = (AlgSpace.ofScheme.map Z.hom).hom := by
      rw [CategoryTheory.ObjectProperty.FullSubcategory.comp_hom, hφA,
        AlgSpace.ofScheme_map_hom]
      exact hpresh
    exact InducedCategory.Hom.ext h
  refine ⟨Over.homMk c0 hc0, Over.homMk φA hg, ?_, ?_⟩
  · exact schemeStackMap_preimage_homOfStrongTrans ev.left
  · show HodgeAtoms.Stack.ofPresheafHom
        (homOfStrongTransAlg (A := AlgSpace.ofScheme.obj Z.left) (B := A.left) r.left) = r.left
    apply strongTrans_eq_of_pt
    intro T x
    rfl

end HodgeAtoms
