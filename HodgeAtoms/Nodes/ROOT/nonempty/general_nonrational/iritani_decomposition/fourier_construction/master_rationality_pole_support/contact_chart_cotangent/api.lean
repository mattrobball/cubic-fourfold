module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_tensor_frame_of_pair
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_tensor_frame_of_pair
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_dual_to_etale_of_carrier_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Stack.MarkedCurveSections HodgeAtoms.Nodes.Concepts
open Scheme.Modules
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- On scheme tests, an isomorphism of carriers intertwines the ordinary
module transitions. -/
theorem contact_trans_carrier_iso {Q : StackInGroupoids.{u}} (M L : StackFiniteLocallyFreeModule Q)
    (e : M.carrier ≅ L.carrier) :
    ∃ α : ∀ y : Q.toSchPseudofunctor.CoGrothendieck, (M.pullback y).obj ≅ (L.pullback y).obj,
      ∀ {w y : Q.toSchPseudofunctor.CoGrothendieck} (a : w ⟶ y),
        (pullback a.base).map (α y).hom ≫ (contactTransIso L a).hom =
          (contactTransIso M a).hom ≫ (α w).hom := by
  obtain ⟨φ, hφ⟩ := stackFiniteLocallyFree_pullbackIso_of_carrier_iso (M₀ := M) (M₁ := L) e
  refine ⟨fun y => (Scheme.Modules.isFiniteLocallyFree y.base).ι.mapIso (φ y), ?_⟩
  intro w y a
  have h := congrArg (fun i => i.hom.hom) (hφ a)
  change ((FiniteLocallyFreeSheaf.pullback a.base).map (φ y).hom).hom ≫
    (stackFiniteLocallyFree_trans L a).hom.hom =
    (stackFiniteLocallyFree_trans M a).hom.hom ≫ (φ w).hom.hom at h
  rw [FiniteLocallyFreeSheaf.pullback_map_hom, Category.assoc, Category.assoc] at h
  have hh := congrArg (fun f => eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
    (M.pullback y)).symm ≫ f) h
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hh
  dsimp only [contactTransIso, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
  rw [Category.assoc]
  exact hh

/-- Pull back the schematic charts of the representing cotangent bundle.
The result applies to every Cartesian line with the specified carrier. -/
theorem contact_chart_cotangent {Q : StackInGroupoids.{u}} {n : ℕ} (i : Fin n)
    (hG : IsGroupoidValued (markedCurveStack.{u} n))
    (hS : (markedCurveStack.{u} n).IsStack Scheme.fppfTopology)
    (b : Q.toSchPseudofunctor ⟶ markedCurveStack n)
    (C : StackFiniteLocallyFreeModule (⟨markedCurveStack n, hG, hS⟩ : StackInGroupoids))
    (hC : IsPrestableMarkedCotangentRepresentation i hG hS C)
    (L : StackFiniteLocallyFreeModule Q)
    (hL : L.carrier ≅ (stackFiniteLocallyFree_pullback (Z := Q)
      (Y := ⟨markedCurveStack n, hG, hS⟩) b C).carrier) :
    let F := Pseudofunctor.CoGrothendieck.map b
    ∃ α : ∀ (y : Q.toSchPseudofunctor.CoGrothendieck)
        (P : PointedPrestableFamily y.base n)
        (e : (familyOf (F.obj y).fiber).space.left.obj ≅ yoneda.obj P.total),
        e.hom ≫ yoneda.map P.toBase = (familyOf (F.obj y).fiber).space.hom.hom →
        (∀ j, yoneda.map (P.marking j) ≫ e.inv = ((familyOf (F.obj y).fiber).marking j).hom) →
        (gwMarkedSectionCotangentLine P.toBase (P.marking i) ≅ (L.pullback y).obj),
      ∀ (w y : Q.toSchPseudofunctor.CoGrothendieck) (a : w ⟶ y)
        (R : PointedPrestableFamily w.base n)
        (d : (familyOf (F.obj w).fiber).space.left.obj ≅ yoneda.obj R.total)
        (hd : d.hom ≫ yoneda.map R.toBase = (familyOf (F.obj w).fiber).space.hom.hom)
        (md : ∀ j, yoneda.map (R.marking j) ≫ d.inv = ((familyOf (F.obj w).fiber).marking j).hom)
        (P : PointedPrestableFamily y.base n)
        (e : (familyOf (F.obj y).fiber).space.left.obj ≅ yoneda.obj P.total)
        (he : e.hom ≫ yoneda.map P.toBase = (familyOf (F.obj y).fiber).space.hom.hom)
        (me : ∀ j, yoneda.map (P.marking j) ≫ e.inv = ((familyOf (F.obj y).fiber).marking j).hom)
        (φ : R.total ⟶ P.total),
        d.hom ≫ yoneda.map φ = (familyHom (F.map a).fiber).left.hom ≫
          Limits.pullback.fst (familyOf (F.obj y).fiber).space.hom.hom
            (AlgSpace.ofScheme.map a.base).hom ≫ e.hom →
        ∀ (hπ : φ ≫ P.toBase = R.toBase ≫ a.base)
          (hσ : R.marking i ≫ φ = a.base ≫ P.marking i),
          (pullback a.base).map (α y P e he me).hom ≫ (contactTransIso L a).hom =
            schemeSectionCotangentPullback P.toBase (P.marking i) R.toBase (R.marking i)
              a.base φ a.base hπ hσ ≫ (α w R d hd md).hom := by
  intro F
  let Z : StackInGroupoids := ⟨markedCurveStack n, hG, hS⟩
  obtain ⟨M, _, ⟨β, hβ⟩, unique⟩ := prestableMarkedCotangentBundle i hG hS
  obtain ⟨u⟩ := unique C hC
  let N := stackFiniteLocallyFree_pullback (Z := Q) (Y := Z) b M
  obtain ⟨γ, hγ⟩ := contact_trans_carrier_iso N L
    (stackFiniteLocallyFree_pullbackCarrierIso (W := Q) (Z := Z) b (A := M) (B := C) u ≪≫ hL.symm)
  refine ⟨fun y P e he me => (β (F.obj y) P e he me).symm ≪≫ γ y, ?_⟩
  intro w y a R d hd md P e he me φ hφ hπ hσ
  have h := hβ (F.obj w) (F.obj y) (F.map a) R d hd md P e he me φ hφ hπ hσ
  have h' : (contactTransIso N a).hom ≫ (β (F.obj w) R d hd md).hom =
      (pullback a.base).map (β (F.obj y) P e he me).hom ≫
        schemeSectionCotangentPullback P.toBase (P.marking i) R.toBase (R.marking i)
          a.base φ a.base hπ hσ := by
    unfold contactTransIso N
    rw [stackFiniteLocallyFree_trans_pullback, Iso.trans_hom, Category.assoc]
    exact h
  dsimp only [Iso.trans_hom, Iso.symm_hom]
  rw [Functor.map_comp, Category.assoc, hγ, ← Category.assoc]
  rw [← Category.assoc _ (β (F.obj w) R d hd md).inv, cancel_mono (γ w).hom]
  apply (cancel_mono (β (F.obj w) R d hd md).hom).mp
  rw [Category.assoc, h', ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end HodgeAtoms.Stack
