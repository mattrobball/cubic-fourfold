module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle
public import SymplecticGeometry.Topology.VectorBundle.Complex.ChernClass.ProjectiveSpace
public import TauCeti.Topology.ComplexProjectiveSpace.Projectivization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle.api
import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class.core_fiber_equiv
import SymplecticGeometry.Topology.VectorBundle.Orientation.Complex.Tensor
import TauCeti.Topology.VectorBundle.Orientation.Complex.FiberwiseEquiv

public section

open Bundle CategoryTheory AlgebraicTopology

namespace HodgeAtoms

/-- The change between two pulled-back trivializations is the change between the original ones at
the image point. -/
private theorem pullback_coordChangeL {K B B' F : Type*} [NontriviallyNormedField K]
    [TopologicalSpace B] [TopologicalSpace B'] [NormedAddCommGroup F] [NormedSpace K F]
    (L : B → Type*) [TopologicalSpace (TotalSpace F L)] [∀ x, AddCommGroup (L x)]
    [∀ x, Module K (L x)] [∀ x, TopologicalSpace (L x)] [FiberBundle F L] [VectorBundle K F L]
    (f : C(B', B)) (e e' : Trivialization F (π F L))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] (x : B')
    (hx : f x ∈ e.baseSet ∩ e'.baseSet) (v : F) :
    (e.pullback f).coordChangeL K (e'.pullback f) x v = e.coordChangeL K e' (f x) v := by
  rw [Trivialization.coordChangeL_apply' (e.pullback f) (e'.pullback f) hx,
    Trivialization.coordChangeL_apply' e e' hx]
  exact congrArg (fun z => (e' z).2) (e.mk_symm hx.1 v)

/-- The weight-one line bundle on the sphere model of projective space is the pull-back of `𝒪(1)`,
so its integral Euler class is the pull-back of the hyperplane class. -/
theorem weightOneLineBundle_eulerClass_eq_hyperplaneClass (n : ℕ) :
    ((TopCat.of (TauCeti.ComplexProjectiveSpace n)).uliftIntegralCohomologyIso 2).hom
        (TauCeti.complexEulerClass (r := 0) ℂ (weightOneLineBundle n).Fiber
          (Module.finrank_self ℂ)) =
      TopCat.singularCohomologyMap
        (TopCat.ofHom
          (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n).toContinuousMap) 2
        (Projectivization.hyperplaneClass (Fin (n + 1) → ℂ)) := by
  let g : C(TauCeti.ComplexProjectiveSpace n, Projectivization ℂ (Fin (n + 1) → ℂ)) :=
    (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n).toContinuousMap
  let Z := Projectivization.twistCore (𝕜 := ℂ) (n := n) 1
  have hbase : ∀ i, (((Z.localTriv i).pullback g).baseSet) = (weightOneLineBundle n).baseSet i := by
    intro i
    ext p
    obtain ⟨v, rfl⟩ := TauCeti.ComplexProjectiveSpace.mk_surjective n p
    rw [weightOneLineBundle_baseSet, TauCeti.ComplexProjectiveSpace.mk_mem_affineOpen_iff]
    show g (TauCeti.ComplexProjectiveSpace.mk n v) ∈ Z.baseSet i ↔ _
    rw [Projectivization.twistCore_baseSet, show g (TauCeti.ComplexProjectiveSpace.mk n v) = _ from
      TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_mk n v,
      Projectivization.mk_mem_affineOpen_iff]
  obtain ⟨φ, hφ⟩ := exists_fiberEquiv_of_coordChangeL_eq (K := ℂ) (F := ℂ) (weightOneLineBundle n)
    (g *ᵖ Z.Fiber) (fun i => (Z.localTriv i).pullback g) hbase (by
      intro i j x hx v
      have hx' : g x ∈ (Z.localTriv i).baseSet ∩ (Z.localTriv j).baseSet := by
        rw [← hbase, ← hbase] at hx
        exact hx
      refine (pullback_coordChangeL Z.Fiber g (Z.localTriv i) (Z.localTriv j) x hx' v).trans ?_
      refine (Z.localTriv_coordChange_eq i j hx' v).trans ?_
      obtain ⟨w, rfl⟩ := TauCeti.ComplexProjectiveSpace.mk_surjective n x
      rw [weightOneLineBundle_coordChange, TauCeti.ComplexProjectiveSpace.ratio_mk,
        Projectivization.twistCore_coordChange_apply, show g (TauCeti.ComplexProjectiveSpace.mk n w) = _ from
        TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_mk n w,
        Projectivization.twistTransition_mk, zpow_one]
      rfl)
  have hE : TauCeti.complexEulerClass (r := 0) ℂ (weightOneLineBundle n).Fiber
      (Module.finrank_self ℂ) = TopCat.singularCohomologyMap (TopCat.ofHom g) 2
        (TauCeti.complexEulerClass (r := 0) ℂ Z.Fiber (Module.finrank_self ℂ)) :=
    TauCeti.complexEulerClass_eq_singularCohomologyMap_of_fiberwise (r := 0)
    (Module.finrank_self ℂ) (Module.finrank_self ℂ) (g := g) (E' := (weightOneLineBundle n).Fiber)
    (E := Z.Fiber) (φ := φ) ((Pullback.continuous_lift ℂ Z.Fiber g).comp hφ)
  rw [hE]
  refine (TopCat.uliftIntegralCohomologyIso_naturality_apply _ 2 _).trans ?_
  exact congrArg _ (Projectivization.complexEulerClass_twistCore_one (n := n))

end HodgeAtoms
