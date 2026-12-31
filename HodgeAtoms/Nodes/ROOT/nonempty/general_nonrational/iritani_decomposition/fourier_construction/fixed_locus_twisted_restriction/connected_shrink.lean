module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.affine_shrink
import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.VCoveringRefinement
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

public section
open AlgebraicGeometry CategoryTheory
namespace HodgeAtoms

/-- A connected affine open neighbourhood of a field-valued point inside a
prescribed open of a smooth affine chart over a Noetherian base. -/
theorem bigJFixed_connected_shrink {A R K : Type} [CommRing A] [IsNoetherianRing A]
    [CommRing R] [Field K] (b : Spec (.of R) ⟶ Spec (.of A)) [Smooth b]
    (y : Spec (.of K) ⟶ Spec (.of R)) (V : (Spec (.of R)).Opens)
    (hy : y (IsLocalRing.closedPoint K) ∈ V) :
    ∃ (L : Type) (_ : CommRing L) (_ : IsNoetherianRing L) (_ : Algebra R L)
      (_ : ConnectedSpace (Spec (.of L)))
      (z : Spec (.of K) ⟶ Spec (.of L)), z ≫ Spec.algebraMap R L = y ∧
      IsOpenImmersion (Spec.algebraMap R L) ∧ Set.range (Spec.algebraMap R L) ⊆ V := by
  obtain ⟨B, hBcomm, hBnoeth, hBalg, z0, hfac0, hopen0, hsub0⟩ :=
    bigJFixed_affine_shrink b y V hy
  letI : CommRing B := hBcomm
  letI : Algebra R B := hBalg
  haveI : IsNoetherianRing B := hBnoeth
  haveI : IsOpenImmersion (Spec.algebraMap R B) := hopen0
  haveI : IsLocallyNoetherian (Spec (.of A)) := isLocallyNoetherian_Spec.mpr inferInstance
  haveI hRloc : IsLocallyNoetherian (Spec (.of R)) := LocallyOfFiniteType.isLocallyNoetherian b
  haveI : IsLocallyNoetherian (Spec (.of B)) := isLocallyNoetherian_Spec.mpr hBnoeth
  let bPt : Spec (.of B) := z0 (IsLocalRing.closedPoint K)
  have hc := Stacks.Chow.isOpen_connectedComponent_of_isLocallyNoetherian (Y := Spec (.of B)) bPt
  let C : (Spec (.of B)).Opens := ⟨connectedComponent bPt, hc⟩
  have hCaff : IsAffine C.toScheme :=
    Stacks.AlgebraicGeometry.isAffine_of_isClopen C ⟨isClosed_connectedComponent, hc⟩
  haveI : IsAffine C.toScheme := hCaff
  have hconn : ConnectedSpace C.toScheme :=
    isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := bPt))
  let e := C.toScheme.isoSpec
  let f : Spec Γ(C.toScheme, ⊤) ⟶ Spec (.of R) := e.inv ≫ C.ι ≫ Spec.algebraMap R B
  haveI hopenf : IsOpenImmersion f := inferInstance
  have hconnL : ConnectedSpace (Spec (.of ↥Γ(C.toScheme, ⊤))) :=
    (Scheme.homeoOfIso e).connectedSpace_iff.mp hconn
  have hLnoeth : IsNoetherianRing ↥Γ(C.toScheme, ⊤) :=
    isLocallyNoetherian_Spec.mp (LocallyOfFiniteType.isLocallyNoetherian f)
  obtain ⟨φ, hφ⟩ := Spec.map_surjective f
  letI : Algebra R ↥Γ(C.toScheme, ⊤) := φ.hom.toAlgebra
  have hf : f = Spec.algebraMap R ↥Γ(C.toScheme, ⊤) := by
    show f = Spec.map (CommRingCat.ofHom (algebraMap R ↥Γ(C.toScheme, ⊤)))
    rw [← hφ, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
  haveI hopenAlg : IsOpenImmersion (Spec.algebraMap R ↥Γ(C.toScheme, ⊤)) := by
    rw [← hf]; infer_instance
  let q : Spec Γ(C.toScheme, ⊤) := e.hom ⟨bPt, mem_connectedComponent⟩
  have hfq : f q = y (IsLocalRing.closedPoint K) := by
    have h1 : e.inv (e.hom (⟨bPt, mem_connectedComponent⟩ : C.toScheme)) =
        ⟨bPt, mem_connectedComponent⟩ :=
      congrArg (fun g : C.toScheme ⟶ C.toScheme =>
        g (⟨bPt, mem_connectedComponent⟩ : C.toScheme)) e.hom_inv_id
    have h2 : Spec.algebraMap R B bPt = y (IsLocalRing.closedPoint K) :=
      congrArg (fun g : Spec (.of K) ⟶ Spec (.of R) =>
        g (IsLocalRing.closedPoint K)) hfac0
    show Spec.algebraMap R B (C.ι (e.inv (e.hom ⟨bPt, mem_connectedComponent⟩))) = _
    rw [h1]
    exact h2
  have hyk : Set.range y ⊆ Set.range (Spec.algebraMap R ↥Γ(C.toScheme, ⊤)) := by
    rw [← hf]
    intro t ht
    obtain ⟨p, rfl⟩ := ht
    have : Subsingleton (PrimeSpectrum K) := Ring.KrullDimLE.subsingleton_primeSpectrum K
    have hp : p = IsLocalRing.closedPoint K := Subsingleton.elim _ _
    rw [hp]
    exact ⟨q, hfq⟩
  refine ⟨↥Γ(C.toScheme, ⊤), inferInstance, hLnoeth, inferInstance, hconnL,
    IsOpenImmersion.lift (Spec.algebraMap R ↥Γ(C.toScheme, ⊤)) y hyk, ?_, hopenAlg, ?_⟩
  · exact IsOpenImmersion.lift_fac _ _ _
  · rw [← hf]
    intro t ht
    obtain ⟨s, rfl⟩ := ht
    exact hsub0 ⟨C.ι (e.inv s), rfl⟩

end HodgeAtoms
