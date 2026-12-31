module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.fiber_stalk_quotient.affine_stalk_comparison.restricted_fiber_chart.residue_comparison
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.fiber_stalk_quotient.affine_stalk_comparison.restricted_fiber_chart.open_pullback
public import Mathlib.AlgebraicGeometry.Fiber

/-!
# The affine chart of an actual scheme-theoretic fibre

The chart is the composite of the restriction comparison, the canonical
residue-field transport, pullback symmetry, and the affine tensor-product
comparison. Its distinguished prime is the image of the actual fibre point.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The explicitly constructed affine chart of the restriction of a fibre,
including the residue-field compatibility, projection identity and prime comap. -/
@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.fiber_stalk_quotient.affine_stalk_comparison.restricted_fiber_chart"]
theorem restrictedFiberChart
    {X S : Scheme.{u}} (f : X ⟶ S) (x : X)
    (V : S.Opens) (hV : IsAffineOpen V) (hs : f x ∈ V)
    (U : X.Opens) (hU : IsAffineOpen U) (hx : x ∈ U)
    (hUV : U ≤ f ⁻¹ᵁ V) :
    let s := f x
    let sV : V.toScheme := ⟨s, hs⟩
    let xU : U.toScheme := ⟨x, hx⟩
    let R := Γ(S, V)
    let T := Γ(X, U)
    let h : R ⟶ T := f.appLE V U hUV
    letI : Algebra R T := h.hom.toAlgebra
    let eV : V.toScheme ≅ Spec R := hV.isoSpec
    let eU : U.toScheme ≅ Spec T := hU.isoSpec
    let p : PrimeSpectrum R := eV.hom sV
    let q : PrimeSpectrum T := eU.hom xU
    letI : p.asIdeal.IsPrime := p.isPrime
    let ks := S.fromSpecResidueField s
    let v := IsOpenImmersion.lift V.ι ks (by
      simpa only [ks, Scheme.range_fromSpecResidueField, Scheme.Opens.range_ι,
        Set.singleton_subset_iff, SetLike.mem_coe] using hs)
    let g := f.resLE V U hUV
    let j := f.fiberι s
    let W := j ⁻¹ᵁ U
    let ρp : R ⟶ CommRingCat.of p.asIdeal.ResidueField :=
      CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)
    let aRF : S.residueField (V.ι sV) ≅ V.toScheme.residueField sV :=
      (IsLocalRing.ResidueField.mapEquiv
        (asIso (V.ι.stalkMap sV)).commRingCatIsoToRingEquiv).toCommRingCatIso
    let eRF : (Spec R).residueField p ≅ V.toScheme.residueField sV :=
      (IsLocalRing.ResidueField.mapEquiv
        (asIso (eV.hom.stalkMap sV)).commRingCatIsoToRingEquiv).toCommRingCatIso
    let α : S.residueField s ≅ CommRingCat.of p.asIdeal.ResidueField :=
      aRF ≪≫ eRF.symm ≪≫ Scheme.Spec.residueFieldIso R p
    let A : W.toScheme ≅ pullback g v :=
      Classical.choose (restrictedFiberOpenPullback f s V hs U hUV)
    let hg : g ≫ eV.hom = eU.hom ≫ Spec.map h :=
      (Scheme.Opens.toSpecΓ_SpecMap_appLE f V U hUV).symm
    let hv : v ≫ eV.hom = Spec.map α.inv ≫ Spec.map ρp :=
      (restrictedFiberResidueComparison V hV s hs).2.2.2
    let B : pullback g v ≅ pullback (Spec.map h) (Spec.map ρp) :=
      asIso (pullback.map g v (Spec.map h) (Spec.map ρp)
        eU.hom (Spec.map α.inv) eV.hom hg hv)
    let C : pullback (Spec.map h) (Spec.map ρp) ≅
        Spec (CommRingCat.of (p.asIdeal.ResidueField ⊗[R] T)) :=
      pullbackSymmetry _ _ ≪≫ pullbackSpecIso R p.asIdeal.ResidueField T
    let θ := A ≪≫ B ≪≫ C
    let i : T ⟶ CommRingCat.of (p.asIdeal.ResidueField ⊗[R] T) :=
      CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom)
    S.presheaf.germ V s hs ≫ S.residue s ≫ α.hom = ρp ∧
      (j ∣_ U) ≫ eU.hom = θ.hom ≫ Spec.map i ∧
      ∃ hy : f.asFiber x ∈ W,
        let r : Spec (CommRingCat.of (p.asIdeal.ResidueField ⊗[R] T)) :=
          θ.hom ⟨f.asFiber x, hy⟩
        Ideal.comap i.hom r.asIdeal = q.asIdeal := by
  intro s sV xU R T h
  let : Algebra R T := h.hom.toAlgebra
  intro eV eU p q ks v g j W ρp aRF eRF α A hg hv B C θ i
  have hα : S.presheaf.germ V s hs ≫ S.residue s ≫ α.hom = ρp :=
    (restrictedFiberResidueComparison V hV s hs).2.2.1
  have hA : A.hom ≫ pullback.fst g v = j ∣_ U :=
    (Classical.choose_spec (restrictedFiberOpenPullback f s V hs U hUV)).1
  have hTensor : (pullbackSpecIso R p.asIdeal.ResidueField T).hom ≫ Spec.map i =
      pullback.snd (Spec.map ρp) (Spec.map h) :=
    pullbackSpecIso_hom_snd R p.asIdeal.ResidueField T
  have hproj : θ.hom ≫ Spec.map i = (j ∣_ U) ≫ eU.hom := by
    have hC : C.hom ≫ Spec.map i = pullback.fst (Spec.map h) (Spec.map ρp) := by
      change ((pullbackSymmetry (Spec.map h) (Spec.map ρp)).hom ≫
        (pullbackSpecIso R p.asIdeal.ResidueField T).hom) ≫ Spec.map i = _
      rw [Category.assoc, hTensor]
      exact pullbackSymmetry_hom_comp_snd _ _
    have hB : B.hom ≫ pullback.fst (Spec.map h) (Spec.map ρp) =
        pullback.fst g v ≫ eU.hom :=
      pullback.lift_fst _ _ _
    change (A.hom ≫ B.hom ≫ C.hom) ≫ Spec.map i = _
    rw [Category.assoc, Category.assoc, hC, hB, ← Category.assoc, hA]
  have hy : f.asFiber x ∈ W := by
    change f.fiberι (f x) (f.asFiber x) ∈ U
    simpa only [Scheme.Hom.fiberι_asFiber] using hx
  refine ⟨hα, hproj.symm, hy, ?_⟩
  have hjx : (j ∣_ U) ⟨f.asFiber x, hy⟩ = xU := by
    apply Subtype.ext
    have he := congrArg (fun k : W.toScheme ⟶ X => k ⟨f.asFiber x, hy⟩)
      (morphismRestrict_ι j U)
    change ((j ∣_ U) ⟨f.asFiber x, hy⟩).val = j (f.asFiber x) at he
    exact he.trans (f.fiberι_asFiber x)
  have hp := congrArg (fun k : W.toScheme ⟶ Spec T => k ⟨f.asFiber x, hy⟩) hproj
  have hp' : Spec.map i (θ.hom ⟨f.asFiber x, hy⟩) = q := by
    change Spec.map i (θ.hom ⟨f.asFiber x, hy⟩) =
      eU.hom ((j ∣_ U) ⟨f.asFiber x, hy⟩) at hp
    exact hp.trans (congrArg eU.hom hjx)
  exact congrArg PrimeSpectrum.asIdeal hp'

end HodgeAtoms
