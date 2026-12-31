module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
import TauCeti.AlgebraicGeometry.Quotient.EquivalenceRelation

/-!
# Quotient properties from a local target basis

For a finite étale equivalence relation `s, t : R ⟶ U` on affine schemes, if locally on
`M = Spec C` (where `C` is the equalizer subring of `s#, t#`) the ring `Γ(R, ⊤)` admits an
`s#`-basis consisting of `d > 0` elements in the image of `t#`, then `q : U ⟶ M` is flat,
surjective, locally of finite presentation, with `Γ(U, ⊤)` projective and faithfully flat over
`C`, and `R` is the kernel pair of `q` (Stacks Project, Proposition 39.23.9, Tag 03BM).
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.FiniteInertiaOfSeparated

universe u

/-- Given a finite étale equivalence relation `s, t : R ⟶ U` on affine schemes such that every
prime of the equalizer subring `C = RingHom.eqLocus (s.appTop).hom (t.appTop).hom` has a principal
open `D(f)` over which `Γ(R, ⊤)_{s#(f)}` has a `Γ(U, ⊤)_f`-basis of `d > 0` elements of the form
`t#(a_i)`, the quotient morphism `q : U ⟶ Spec C` is flat, surjective, locally of finite
presentation, makes `Γ(U, ⊤)` projective and faithfully flat over `C`, and has `t, s : R ⟶ U` as
its kernel pair (Stacks Project, Proposition 39.23.9, Tag 03BM). -/
@[blueprint "finite_inertia_of_separated.affine_finite_etale_quotient_of_local_target_basis"]
theorem affine_finite_etale_quotient_of_local_target_basis
    {U R : Scheme.{u}} [IsAffine U] [IsAffine R]
    {s t : R ⟶ U} (hRel : EtaleEquivRel s t) [IsFinite s] [IsFinite t]
    (hLoc : ∀ p : PrimeSpectrum (RingHom.eqLocus (s.appTop).hom (t.appTop).hom),
      ∃ (f : RingHom.eqLocus (s.appTop).hom (t.appTop).hom) (_ : f ∉ p.asIdeal)
        (d : ℕ) (_ : 0 < d) (a : Fin d → Γ(U, ⊤)),
        let Af := Localization.Away (f : Γ(U, ⊤))
        let Bf := Localization.Away ((s.appTop).hom (f : Γ(U, ⊤)))
        let σf : Af →+* Bf := IsLocalization.map Bf (s.appTop).hom
          (show Submonoid.powers (f : Γ(U, ⊤)) ≤
              Submonoid.comap (s.appTop).hom (Submonoid.powers ((s.appTop).hom (f : Γ(U, ⊤)))) from
            Submonoid.powers_le.mpr (Submonoid.mem_powers ((s.appTop).hom (f : Γ(U, ⊤)))))
        letI : Algebra Af Bf := σf.toAlgebra
        let v : Fin d → Bf := fun i => algebraMap Γ(R, ⊤) Bf ((t.appTop).hom (a i))
        LinearIndependent Af v ∧ Submodule.span Af (Set.range v) = ⊤) :
    let C := RingHom.eqLocus (s.appTop).hom (t.appTop).hom
    let M : Scheme.{u} := Spec (CommRingCat.of C)
    let q : U ⟶ M := U.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom C.subtype)
    letI : Algebra C Γ(U, ⊤) := C.subtype.toAlgebra
    Flat q ∧ Surjective q ∧ LocallyOfFinitePresentation q ∧
      Module.Projective C Γ(U, ⊤) ∧ Module.FaithfullyFlat C Γ(U, ⊤) ∧
      IsKernelPair q t s := by
  dsimp only
  have hq : U.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
      ((s.appTop).hom.eqLocus (t.appTop).hom).subtype)
      = Scheme.Hom.affineCoequalizerπ s t := by
    rw [Scheme.Hom.affineCoequalizerπ_def]
    rfl
  rw [hq]
  have hft : Etale s := hRel.etale_s
  have hFlat_s : Flat s := (Etale.iff_flat_and_formallyUnramified.mp hft).1
  have hLfp_s : LocallyOfFinitePresentation s := (Etale.iff_flat_and_formallyUnramified.mp hft).2.2
  haveI : IsEquivalenceRelation s t := hRel.swap.isEquivalenceRelation
  haveI : Flat s := hFlat_s
  haveI : LocallyOfFinitePresentation s := hLfp_s
  letI := s.appTop.hom.toAlgebra
  haveI hFinAB : Module.Finite Γ(U, ⊤) Γ(R, ⊤) := s.finite_appTop
  haveI hFlatAB : Module.Flat Γ(U, ⊤) Γ(R, ⊤) := HasRingHomProperty.appTop @Flat s hFlat_s
  haveI hFPAB : Algebra.FinitePresentation Γ(U, ⊤) Γ(R, ⊤) :=
    HasRingHomProperty.appTop @LocallyOfFinitePresentation s hLfp_s
  haveI hFpmAB : Module.FinitePresentation Γ(U, ⊤) Γ(R, ⊤) :=
    Module.FinitePresentation.of_finite_of_finitePresentation Γ(U, ⊤) Γ(R, ⊤)
  haveI hProjAB : Module.Projective Γ(U, ⊤) Γ(R, ⊤) :=
    Module.Flat.projective_of_finitePresentation (R := Γ(U, ⊤)) (M := Γ(R, ⊤))
  have h := AlgebraicGeometry.Scheme.Hom.isSpecEquivRel_appTop s t
  have hProjC := h.projective
  have hFaith := h.faithfullyFlat
  have πflat := AlgebraicGeometry.Scheme.Hom.flat_affineCoequalizerπ s t
  have πsurj := AlgebraicGeometry.Scheme.Hom.surjective_affineCoequalizerπ s t
  have πlfp := AlgebraicGeometry.Scheme.Hom.locallyOfFinitePresentation_affineCoequalizerπ s t
  have πkp := AlgebraicGeometry.Scheme.Hom.isKernelPair_affineCoequalizerπ s t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact πflat
  · exact πsurj
  · exact πlfp
  · exact hProjC
  · exact hFaith
  · exact πkp.flip

end HodgeAtoms.Stack.FiniteInertiaOfSeparated
