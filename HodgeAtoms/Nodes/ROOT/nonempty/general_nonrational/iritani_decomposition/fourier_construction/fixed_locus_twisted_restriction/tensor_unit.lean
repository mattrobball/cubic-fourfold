module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dense_iso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_presheaf_of_tensor.big_site_tensor_comparison
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_affine_bundle_equiv
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite HodgeAtoms.Stack
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A trivialized right tensor factor can be removed, by comparing
the presheaf tensor on affine tests and descending. -/
theorem bigJFixed_tensor_unit {A : StackInGroupoids.{u}} (L N : StackFiniteLocallyFreeModule A)
    (e : N.carrier ≅ (stackFiniteLocallyFree_unit A).carrier) :
    Nonempty (L.carrier ≅ (stackFiniteLocallyFree_tensor L N).carrier) := by
  let R := StackBigFlatSite.structureSheaf A.toSchPseudofunctor A.isGroupoid
  let C := A.toSchPseudofunctor.CoGrothendieck
  let p : {z : C // IsAffine z.base} → C := Subtype.val
  let J := (Pseudofunctor.CoGrothendieck.forget A.toSchPseudofunctor).restrictedTopology
    Scheme.fppfTopology
  have hd : (inducedFunctor p).IsCoverDense J := by
    constructor
    intro z
    let U := z.base.affineCover
    let X : U.I₀ → C := fun i =>
      ⟨U.X i, (A.toSchPseudofunctor.map (U.f i).op.toLoc).toFunctor.obj z.fiber⟩
    let f : ∀ i, X i ⟶ z := fun i => ⟨U.f i, 𝟙 _⟩
    have h : Sieve.generate (Presieve.ofArrows X f) ∈ J z := by
      refine Precoverage.generate_mem_toGrothendieck ?_
      rw [Precoverage.mem_comap_iff, GrothendieckTopology.mem_toPrecoverage_iff,
        Presieve.map_ofArrows]
      exact Scheme.zariskiTopology_le_fppfTopology _ U.mem_grothendieckTopology
    refine J.superset_covering ?_ h
    rintro Y a ⟨Z, g, b, hb, he⟩
    cases hb with
    | mk i =>
      exact ⟨⟨⟨X i, show IsAffine (z.base.affineCover.X i) from inferInstance⟩, g, f i, he⟩⟩
  obtain ⟨v⟩ := stackFiniteLocallyFree_unit_carrierIso A
  let u : N.carrier.val ≅ 𝟙_ (PresheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R).obj) :=
    (SheafOfModules.forget _).mapIso (e ≪≫ v)
  obtain ⟨c, hc⟩ := stackFiniteLocallyFree_bigSiteTensorComparison L N
  let i := (ρ_ L.carrier.val).symm ≪≫ (Iso.refl L.carrier.val ⊗ᵢ u.symm)
  let d := i.hom ≫ c
  have h (x : {z : C // IsAffine z.base}) : IsIso (d.app (op (p x))) := by
    have := hc (p x) x.property
    change IsIso (((PresheafOfModules.evaluation _ (op (p x))).map i.hom) ≫ c.app _)
    infer_instance
  refine bigJFixed_dense_iso p hd _ _ (fun x => asIso (d.app (op (p x)))) ?_
  exact fun f m => PresheafOfModules.naturality_apply d f.op m

end HodgeAtoms
