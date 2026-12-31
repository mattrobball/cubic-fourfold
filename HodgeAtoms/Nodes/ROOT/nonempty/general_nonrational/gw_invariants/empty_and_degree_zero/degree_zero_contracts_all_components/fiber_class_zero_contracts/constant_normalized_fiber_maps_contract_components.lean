module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_data_public.complexFiberFamilyOf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_data_public.complexFiberComponents.api
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

local notation "B" => Spec (CommRingCat.of ℂ)
local notation "P" => Over.mk (ProjectiveSpace.toBase (Fin 2) B)

/-- If every normalization parametrization of the fiber map is constant, then each irreducible
component of the fiber is contracted by the original map. -/
@[blueprint "constant_normalized_fiber_maps_contract_components"]
theorem constantNormalizedFiberMapsContractComponents
    (Y : Over B) (n : ℕ)
    (ξ : MarkedMapObject Y.hom (𝟙 B) n)
    (hconst : ∀ (p : ComplexFiberParametrization Y (S := Over.mk (𝟙 B)) n ξ
        (𝟙 (Over.mk (𝟙 B))))
        (v : complexFiberComponents Y (S := Over.mk (𝟙 B)) n ξ
          (𝟙 (Over.mk (𝟙 B)))),
      ∃ y : Y.left, ∀ x : (Over.mk (ProjectiveSpace.toBase (Fin 2) B)).left,
        (complexFiberFamilyOf Y (S := Over.mk (𝟙 B)) n ξ
          (𝟙 (Over.mk (𝟙 B))) p v).left x = y) :
    ∀ E : Set (ξ.of.obj.pullback (𝟙 B)).curve.total,
      E ∈ irreducibleComponents (ξ.of.obj.pullback (𝟙 B)).curve.total →
      (ξ.of.obj.pullback (𝟙 B)).IsContractedComponent E := by
  intro E hE
  refine (PrestableMap.isContractedComponent_iff _).mpr ⟨hE, ?_⟩
  let s := 𝟙 (Over.mk (𝟙 B))
  obtain ⟨p⟩ := complexFiberParametrization_nonempty Y n ξ s
  obtain ⟨v, hv⟩ := p.exists_closure_image_eq (E := E) hE
  obtain ⟨y, hy⟩ := hconst p v
  let π := ξ.of.obj.curve.toBase
  let D : Scheme := pullback π s.left
  let ρ : D ⟶ B := pullback.snd π s.left
  have : PrestableFamily π := ξ.of.obj.curve.prestableFamily
  have : PrestableFamily ρ := inferInstanceAs (PrestableFamily (pullback.snd π s.left))
  have : IsProper ρ := inferInstance
  have hn := prestableFamily_geometricFiber_nodal π ℂ s.left
  have : IsReduced D := hn.1
  obtain ⟨hqc, hqs, hN, hfin, -, hcomponents⟩ :=
    generic_point_normalization_geometry ℂ D ρ hn.2.1
  let ν := D.fromGenericPointScheme.fromNormalization
  let U := D.fromGenericPointScheme.normalization.irreducibleComponentOpen (p.component v)
  -- The normalized component is open, and the normalization has closed image on it.
  have hU : Set.range U.ι = p.component v := by
    rw [Scheme.Opens.range_ι]
    exact (hcomponents _ (p.component_mem v)).1
  have hν : ν '' p.component v = E := by
    have hc := ν.isClosedMap _ (isClosed_of_mem_irreducibleComponents _ (p.component_mem v))
    exact hc.closure_eq.symm.trans hv
  let q := pullback.fst (pullback.snd Y.hom (𝟙 B)) (𝟙 B)
  let r := pullback.fst Y.hom (𝟙 B)
  have : IsIso q := (IsPullback.of_hasPullback (pullback.snd Y.hom (𝟙 B)) (𝟙 B)).isIso_fst_of_isIso
  have : IsIso r := (IsPullback.of_hasPullback Y.hom (𝟙 B)).isIso_fst_of_isIso
  have hproj : ((markedMapPull Y.hom n s).obj ξ).of.obj.map ≫ pullback.fst Y.hom (𝟙 B) =
      (ξ.of.obj.pullback (𝟙 B)).map ≫ q ≫ r :=
    (MarkedMapPrestack.pull_map_fst s ξ).trans
      (PrestableMap.pullback_map_fst_assoc ξ.of.obj (𝟙 B) r).symm
  have hxy (x : D) (hx : x ∈ E) :
      r (q ((ξ.of.obj.pullback (𝟙 B)).map x)) = y := by
    obtain ⟨z, hz, rfl⟩ := (show x ∈ ν '' p.component v from hν.symm ▸ hx)
    obtain ⟨u, rfl⟩ := (show z ∈ Set.range U.ι from hU.symm ▸ hz)
    obtain ⟨t, rfl⟩ := (p.iso v).hom.surjective u
    have ht : (complexFiberFamilyOf Y n ξ s p v).left t = y := hy t
    rw [complexFiberFamilyOf_left] at ht
    erw [hproj] at ht
    simp only [Scheme.Hom.comp_apply] at ht
    exact ht
  rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩
  exact q.injective (r.injective ((hxy x hx).trans (hxy z hz).symm))

end HodgeAtoms
