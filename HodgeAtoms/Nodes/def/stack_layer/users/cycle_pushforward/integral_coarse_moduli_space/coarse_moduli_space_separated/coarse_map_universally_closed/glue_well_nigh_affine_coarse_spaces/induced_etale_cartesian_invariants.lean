module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FiniteFlat
public import StacksFrontier.AlgebraicGeometry.Groupoids.Basic
public import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.Basic
import StacksFrontier.AlgebraicGeometry.Groupoids.FiniteFlatAffine.EtaleInvariantRingMapAssembly

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Tag 0DT9 step for `glue_well_nigh_affine_coarse_spaces_induced_etale`, in the form in which
it is used in Tag 0DUQ: for groupoid schemes `G'` and `G` over a base scheme, with affine
object and arrow schemes, finite locally free source and target maps, and a morphism `F` of
groupoid schemes whose map on object schemes is étale, the source, target and stabilizer
squares of `F` being cartesian in schemes, the compatible map `m : U' → U` between the affine
coarse schemes whose maps on global sections are injective with image exactly the invariant
sections is étale: every invariant section lies in the image, and the pullback of every
section of `U` (resp. `U'`) is invariant. The stabilizer square and the finite locally free
hypotheses are essential
(Tag 0DT9): without them the invariant equalizers need not be preserved by the base change.
By `AlgebraicGeometry.GroupoidScheme.etale_invariantRingMap` the map on invariant rings is
étale, and the hypotheses identify the global sections of `U` and `U'` with those invariant
rings and the map of `m` with that map. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_induced_etale_cartesian_invariants"]
theorem wellNighAffine_coarseInduced_etale_ofCartesianInvariants
    (Bs : Scheme.{u}) (G G' : Stacks.Groupoids.GroupoidScheme Bs) (F : G'.Hom G)
    (U U' : Scheme.{u}) (hU : IsAffine U) (hU' : IsAffine U')
    (hGobj : IsAffine G.objects.left) (hGarr : IsAffine G.arrows.left)
    (hG'obj : IsAffine G'.objects.left) (hG'arr : IsAffine G'.arrows.left)
    (q : G.objects.left ⟶ U) (pP : G'.objects.left ⟶ U') (m : U' ⟶ U)
    (hGsrc : Stacks.Morphisms.IsFiniteLocallyFree G.source.left)
    (hGtgt : Stacks.Morphisms.IsFiniteLocallyFree G.target.left)
    (hG'src : Stacks.Morphisms.IsFiniteLocallyFree G'.source.left)
    (hG'tgt : Stacks.Morphisms.IsFiniteLocallyFree G'.target.left)
    (hgP : Etale F.mapObjects.left)
    (hsq : IsPullback F.mapArrows.left G'.source.left G.source.left F.mapObjects.left)
    (htsq : IsPullback F.mapArrows.left G'.target.left G.target.left F.mapObjects.left)
    (hstab : IsPullback (Stacks.AlgebraicGeometry.stabilizerMap F).left
      (Stacks.AlgebraicGeometry.stabilizer G').hom (Stacks.AlgebraicGeometry.stabilizer G).hom
      F.mapObjects.left)
    (hcompat : pP ≫ m = F.mapObjects.left ≫ q)
    (hqinj : Function.Injective q.appTop.hom) (hpPinj : Function.Injective pP.appTop.hom)
    (hqEq : ∀ x : ↥(Γ(G.objects.left, ⊤)),
      G.source.left.appTop.hom x = G.target.left.appTop.hom x →
        ∃ a : ↥(Γ(U, ⊤)), q.appTop.hom a = x)
    (hpPEq : ∀ x : ↥(Γ(G'.objects.left, ⊤)),
      G'.source.left.appTop.hom x = G'.target.left.appTop.hom x →
        ∃ a : ↥(Γ(U', ⊤)), pP.appTop.hom a = x)
    (hqInv : ∀ a : ↥(Γ(U, ⊤)),
      G.source.left.appTop.hom (q.appTop.hom a) =
        G.target.left.appTop.hom (q.appTop.hom a))
    (hpPInv : ∀ a : ↥(Γ(U', ⊤)),
      G'.source.left.appTop.hom (pP.appTop.hom a) =
        G'.target.left.appTop.hom (pP.appTop.hom a)) :
    Etale m := by
  have : IsAffine U := hU
  have : IsAffine U' := hU'
  have : IsAffine G.objects.left := hGobj
  have : IsAffine G.arrows.left := hGarr
  have : IsAffine G'.objects.left := hG'obj
  have : IsAffine G'.arrows.left := hG'arr
  have : Stacks.Morphisms.IsFiniteLocallyFree G.source.left := hGsrc
  have : Stacks.Morphisms.IsFiniteLocallyFree G.target.left := hGtgt
  have : Stacks.Morphisms.IsFiniteLocallyFree G'.source.left := hG'src
  have : Stacks.Morphisms.IsFiniteLocallyFree G'.target.left := hG'tgt
  have : Etale F.mapObjects.left := hgP
  rw [HasRingHomProperty.iff_of_isAffine (P := @Etale)]
  -- `q` and `pP` identify global sections with the invariant rings.
  let eHom : Γ(U, ⊤) →+* ↥(Stacks.AlgebraicGeometry.invariantRing G) :=
    q.appTop.hom.codRestrict (Stacks.AlgebraicGeometry.invariantRing G) fun a => by
      rw [Stacks.AlgebraicGeometry.invariantRing, RingHom.mem_eqLocus]
      exact hqInv a
  let e'Hom : Γ(U', ⊤) →+* ↥(Stacks.AlgebraicGeometry.invariantRing G') :=
    pP.appTop.hom.codRestrict (Stacks.AlgebraicGeometry.invariantRing G') fun a => by
      rw [Stacks.AlgebraicGeometry.invariantRing, RingHom.mem_eqLocus]
      exact hpPInv a
  have heHom_inj : Function.Injective eHom :=
    (RingHom.injective_codRestrict).mpr hqinj
  have he'Hom_inj : Function.Injective e'Hom :=
    (RingHom.injective_codRestrict).mpr hpPinj
  have heHom_surj : Function.Surjective eHom := by
    intro x
    obtain ⟨a, ha⟩ := hqEq x.1 <| by
      rw [← RingHom.mem_eqLocus]
      exact x.2
    refine ⟨a, ?_⟩
    ext
    simpa [eHom, RingHom.codRestrict_apply] using ha
  have he'Hom_surj : Function.Surjective e'Hom := by
    intro x
    obtain ⟨a, ha⟩ := hpPEq x.1 <| by
      rw [← RingHom.mem_eqLocus]
      exact x.2
    refine ⟨a, ?_⟩
    ext
    simpa [e'Hom, RingHom.codRestrict_apply] using ha
  let e : Γ(U, ⊤) ≃+* ↥(Stacks.AlgebraicGeometry.invariantRing G) :=
    RingEquiv.ofBijective eHom ⟨heHom_inj, heHom_surj⟩
  let e' : Γ(U', ⊤) ≃+* ↥(Stacks.AlgebraicGeometry.invariantRing G') :=
    RingEquiv.ofBijective e'Hom ⟨he'Hom_inj, he'Hom_surj⟩
  -- Compatibility of `m` with `F` is the invariant-ring map, up to these identifications.
  have hsquare :
      e'.toRingHom.comp m.appTop.hom =
        (Stacks.AlgebraicGeometry.GroupoidScheme.invariantRingMap F).comp e.toRingHom := by
    ext a
    rw [RingHom.comp_apply, RingHom.comp_apply, Stacks.AlgebraicGeometry.GroupoidScheme.coe_invariantRingMap]
    have hcoe : ((e.toRingHom a : Stacks.AlgebraicGeometry.invariantRing G) : Γ(G.objects.left, ⊤)) =
        q.appTop.hom a := by
      change ((eHom a : Stacks.AlgebraicGeometry.invariantRing G) : Γ(G.objects.left, ⊤)) = q.appTop.hom a
      exact RingHom.codRestrict_apply _ _ _ a
    have hcoe' :
        ((e'.toRingHom (m.appTop.hom a) : Stacks.AlgebraicGeometry.invariantRing G') : Γ(G'.objects.left, ⊤)) =
          pP.appTop.hom (m.appTop.hom a) := by
      change ((e'Hom (m.appTop.hom a) : Stacks.AlgebraicGeometry.invariantRing G') : Γ(G'.objects.left, ⊤)) =
        pP.appTop.hom (m.appTop.hom a)
      exact RingHom.codRestrict_apply _ _ _ _
    rw [hcoe, hcoe']
    rw [← RingHom.comp_apply, ← RingHom.comp_apply, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp]
    exact congrArg (fun φ : G'.objects.left ⟶ U => φ.appTop.hom a) hcompat
  have hm :
      m.appTop.hom =
        e'.symm.toRingHom.comp ((Stacks.AlgebraicGeometry.GroupoidScheme.invariantRingMap F).comp e.toRingHom) := by
    rw [← hsquare]
    ext a
    exact (e'.symm_apply_apply (m.appTop.hom a)).symm
  rw [hm]
  have hcomp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
      {f : R →+* S} {g : S →+* T} (hf : f.Etale) (hg : g.Etale) : (g.comp f).Etale :=
    RingHom.Etale.stableUnderComposition f g hf hg
  exact hcomp
    (hcomp (RingHom.Etale.of_bijective e.bijective)
      (Stacks.AlgebraicGeometry.GroupoidScheme.etale_invariantRingMap F hsq htsq hstab))
    (RingHom.Etale.of_bijective e'.symm.bijective)

end HodgeAtoms.Stack
