module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.punctured_test
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.special_pullback
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.punctured_ideal
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import TauCeti.RingTheory.Spectrum.Prime.Topology

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open _root_.AlgebraicGeometry HodgeAtoms.extendedReesAlgebra

set_option backward.isDefEq.respectTransparency false in
/-- On an affine Rees chart the zero fibre of a parameter-regular stack
closure is represented by the associated graded of the restricted ideal.
The comparison uses the canonical symbol and graded maps. -/
theorem regularSpecialization_closureChart {B : Scheme.{0}} {W V : StackOver B}
    {w : StackOver.Hom W V} (D : StackDeformationSpace w)
    (L : ClosedSubstack D.total.X) (CE : ClosedSubstack V.X)
    (eq : L.inverseImage (D.zero.openComplement D.total).2.left =
      CE.inverseImage D.openProjection.left)
    {R A C : Type} [CommRing R] [CommRing A] [CommRing C]
    (J : Ideal R) (K : Ideal A) (f : R →+* A) (hf : Function.Surjective f)
    (e : J.map f = K) (h : J ≤ K.comap f) :
    let H := extendedReesAlgebra J
    let t := param J
    let π := Spec.map (CommRingCat.ofHom (algebraMap R H))
    let σ : Spec (.of J.AssociatedGraded) ⟶ Spec (.of H) := Spec.map (CommRingCat.ofHom (symbol J).toRingHom)
    let ι : Spec (.of K.AssociatedGraded) ⟶ Spec (.of J.AssociatedGraded) :=
      Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map f h))
    ∀ (a : H →+* C) (_ : Function.Surjective a) (_ : IsSMulRegular C (a t))
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of C))) L.toStack)
      (u : StackInGroupoids.Hom (schemeStack (Spec (.of H))) D.total.X)
      (_ : IsTwoCartesian s (schemeStackMap (Spec.map (CommRingCat.ofHom a))) (L.inclusionOver D.total).left u)
      (r : StackInGroupoids.Hom (schemeStack (Spec (.of R))) V.X)
      (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (u.vcomp D.projection.left) ((schemeStackMap π).vcomp r)))
      (p : Spec (.of H) ⟶ 𝔸(PUnit.{1}; B))
      (_ : u.vcomp D.parameter = schemeStackMap p)
      (_ : p ⁻¹ᵁ (𝔸(PUnit.{1}; B)).basicOpen (AffineSpace.coord B PUnit.unit) =
        PrimeSpectrum.basicOpen t)
      (_ : ∀ (T : Scheme.{0}) (v : T ⟶ Spec (.of R)),
        CE.objects.prop ⟨op T⟩ ((r.app ⟨op T⟩).toFunctor.obj ⟨⟨v⟩⟩) ↔
          ∃ b : T ⟶ Spec (.of A), b ≫ Spec.map (CommRingCat.ofHom f) = v),
      ∃ z : StackInGroupoids.Hom (schemeStack (Spec (.of K.AssociatedGraded))) L.toStack,
        IsTwoCartesian z (schemeStackMap ι) (L.inclusionOver D.total).left ((schemeStackMap σ).vcomp u) := by
  intro H t π σ ι a ha reg s u sq r iso p hp ho cut
  obtain ⟨iso⟩ := iso
  have punct := regularSpecialization_puncturedIdeal f a (algebraMap R H) hf ha t
  have loc : (RingHom.ker a).map (algebraMap H (Localization.Away t)) =
      ((RingHom.ker f).map (algebraMap R H)).map (algebraMap H (Localization.Away t)) := by
    apply punct
    intro M _ v hv
    let T := Spec (.of M)
    let b := Spec.map (CommRingCat.ofHom v)
    let x := (u.app ⟨op T⟩).toFunctor.obj ⟨⟨b⟩⟩
    have par : ((D.parameter.app ⟨op T⟩).toFunctor.obj x).down.as = b ≫ p :=
      congrArg (fun η : (schemeStack (Spec (.of H))).toSchPseudofunctor ⟶
        (schemeStack (𝔸(PUnit.{1}; B))).toSchPseudofunctor =>
          ((η.app ⟨op T⟩).toFunctor.obj ⟨⟨b⟩⟩).down.as) hp
    have opn : Set.range (((D.parameter.app ⟨op T⟩).toFunctor.obj x).down.as).base ⊆
        ((𝔸(PUnit.{1}; B)).basicOpen (AffineSpace.coord B PUnit.unit) : Set (𝔸(PUnit.{1}; B))) := by
      rw [par]
      rintro _ ⟨y, rfl⟩
      change b y ∈ p ⁻¹ᵁ (𝔸(PUnit.{1}; B)).basicOpen (AffineSpace.coord B PUnit.unit)
      rw [ho]
      change (y : PrimeSpectrum M) ∈ PrimeSpectrum.basicOpen (v t)
      rw [(PrimeSpectrum.basicOpen_eq_top_iff _).mpr hv]
      trivial
    refine (regularSpecialization_puncturedTest D L CE eq sq b opn).trans ?_
    let _ := CE.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op T⟩
    have hobj : (D.projection.left.app ⟨op T⟩).toFunctor.obj x ≅
        (r.app ⟨op T⟩).toFunctor.obj ⟨⟨b ≫ π⟩⟩ :=
      (Cat.Hom.toNatIso (@Pseudofunctor.StrongTrans.isoApp _ _ _ _ _ _ _ _ iso ⟨op T⟩)).app ⟨⟨b⟩⟩
    exact ((CE.objects.prop ⟨op T⟩).prop_iff_of_iso hobj).trans (cut T (b ≫ π))
  obtain ⟨b, pb⟩ := regularSpecialization_specialPullback J K f hf e h a ha
    (Localization.Away t) reg loc
  exact ⟨(schemeStackMap b).vcomp s, isTwoCartesian_paste_left sq
    (schemePullbackIsTwoCartesian pb) rfl rfl⟩

end HodgeAtoms.Stack
