module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.api.stackFiniteLocallyFree_trans_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c_pullback_map_helpers.stack_finite_locally_free_carrier_iso_of_pullback_iso

/-! # Finite locally free modules on a scheme stack are determined at the identity point -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Two finite locally free modules on the stack of a scheme with isomorphic values at the
identity point have isomorphic carriers. -/
theorem schemeStack_carrierIso_of_identity {B : Scheme.{u}}
    (M N : StackFiniteLocallyFreeModule (schemeStack B))
    (e : M.pullback ⟨B, show ULift.{u + 1} (Discrete (B ⟶ B)) from ⟨⟨𝟙 B⟩⟩⟩ ≅
      N.pullback ⟨B, show ULift.{u + 1} (Discrete (B ⟶ B)) from ⟨⟨𝟙 B⟩⟩⟩) :
    Nonempty (M.carrier ≅ N.carrier) := by
  let z : (schemeStack B).toSchPseudofunctor.CoGrothendieck :=
    ⟨B, show ULift.{u + 1} (Discrete (B ⟶ B)) from ⟨⟨𝟙 B⟩⟩⟩
  have harrow : ∀ y : (schemeStack B).toSchPseudofunctor.CoGrothendieck, Nonempty (y ⟶ z) := by
    rintro ⟨V, ⟨⟨p⟩⟩⟩
    obtain ⟨k, -⟩ := exists_schemeStack_arrow p (𝟙 B) p (Category.comp_id p)
    exact ⟨k⟩
  have huniq : ∀ (y : (schemeStack B).toSchPseudofunctor.CoGrothendieck) (k k' : y ⟶ z),
      k = k' := by
    rintro ⟨V, ⟨⟨p⟩⟩⟩ k k'
    apply schemeStack_arrow_ext
    have h := schemeStack_arrow_base (p := p) (w := 𝟙 B) k
    have h' := schemeStack_arrow_base (p := p) (w := 𝟙 B) k'
    rw [Category.comp_id] at h h'
    exact h.trans h'.symm
  let a : ∀ y : (schemeStack B).toSchPseudofunctor.CoGrothendieck, y ⟶ z :=
    fun y => Classical.choice (harrow y)
  let Φ : ∀ {y : (schemeStack B).toSchPseudofunctor.CoGrothendieck} (_ : y ⟶ z),
      M.pullback y ≅ N.pullback y := fun {y} k =>
    (stackFiniteLocallyFree_trans M k).symm ≪≫
      (FiniteLocallyFreeSheaf.pullback k.base).mapIso e ≪≫ stackFiniteLocallyFree_trans N k
  have key : ∀ {y' y : (schemeStack B).toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y)
      (k : y ⟶ z),
      (FiniteLocallyFreeSheaf.pullback f.base).mapIso (Φ k) ≪≫ stackFiniteLocallyFree_trans N f =
        stackFiniteLocallyFree_trans M f ≪≫ Φ (f ≫ k) := by
    intro y' y f k
    have hn := (FiniteLocallyFreeSheaf.pullbackComp f.base k.base).hom.naturality e.hom
    have hn' : (FiniteLocallyFreeSheaf.pullbackComp f.base k.base).hom.app (M.pullback z) ≫
        (FiniteLocallyFreeSheaf.pullback (f.base ≫ k.base)).map e.hom ≫
          (FiniteLocallyFreeSheaf.pullbackComp f.base k.base).inv.app (N.pullback z) =
        (FiniteLocallyFreeSheaf.pullback f.base).map
          ((FiniteLocallyFreeSheaf.pullback k.base).map e.hom) := by
      rw [← Category.assoc, ← hn, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
      rfl
    apply Iso.ext
    have hM := congrArg Iso.inv (stackFiniteLocallyFree_trans_comp M f k)
    have hN := congrArg Iso.hom (stackFiniteLocallyFree_trans_comp N f k)
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Functor.mapIso_hom,
      Functor.mapIso_inv, Iso.app_hom, Iso.app_inv, Category.assoc] at hM hN
    change (FiniteLocallyFreeSheaf.pullback f.base).map
          ((stackFiniteLocallyFree_trans M k).inv ≫
            (FiniteLocallyFreeSheaf.pullback k.base).map e.hom ≫
              (stackFiniteLocallyFree_trans N k).hom) ≫ (stackFiniteLocallyFree_trans N f).hom =
      (stackFiniteLocallyFree_trans M f).hom ≫
        (stackFiniteLocallyFree_trans M (f ≫ k)).inv ≫
          (FiniteLocallyFreeSheaf.pullback (f.base ≫ k.base)).map e.hom ≫
            (stackFiniteLocallyFree_trans N (f ≫ k)).hom
    rw [hM, hN]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Functor.map_comp]
    rw [reassoc_of% hn']
  have hφ : ∀ {y' y : (schemeStack B).toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (FiniteLocallyFreeSheaf.pullback f.base).mapIso (Φ (a y)) ≪≫
          stackFiniteLocallyFree_trans N f =
        stackFiniteLocallyFree_trans M f ≪≫ Φ (a y') := by
    intro y' y f
    rw [huniq y' (a y') (f ≫ a y)]
    exact key f (a y)
  obtain ⟨c, -⟩ := stackFiniteLocallyFree_carrierIso_of_pullbackIso (M₀ := M) (M₁ := N)
    (fun y => Φ (a y)) hφ
  exact ⟨c⟩

end HodgeAtoms.Stack
