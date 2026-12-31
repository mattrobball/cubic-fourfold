module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.marking_geometry_of_fppf_models
import TauCeti.AlgebraicGeometry.Curves.Node.Descent
import TauCeti.AlgebraicGeometry.Descent.Proper
import TauCeti.AlgebraicGeometry.Geometrically.Descent
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import StacksFrontier.AlgebraicGeometry.Descent.MorphismPropertyTopology.FppfLocalAtTarget

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

/-- Prestable families satisfy fppf descent of properties: properness, geometric
connectedness and nodality all descend along faithfully flat quasi-compact maps. -/
private theorem prestableFamily_isLocalAtTarget_fppf :
    MorphismProperty.IsLocalAtTarget (@PrestableFamily : MorphismProperty Scheme.{u})
      Scheme.fppfPrecoverage := by
  have hgc : MorphismProperty.DescendsAlong @GeometricallyConnected.{u} @Surjective := by
    rw [GeometricallyConnected.eq_geometrically]
    exact geometrically_descendsAlong_surjective _ fun p _ _ _ h => by
      let : ConnectedSpace _ := h
      exact p.surjective.connectedSpace p.continuous
  have hpre : MorphismProperty.DescendsAlong (@PrestableFamily : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
    { of_isPullback := fun h hg hf =>
        { toIsProper := MorphismProperty.of_isPullback_of_descendsAlong h hg hf.toIsProper
          toGeometricallyConnected := MorphismProperty.of_isPullback_of_descendsAlong
            h hg.1.1 hf.toGeometricallyConnected
          atWorstNodalOfRelativeDimensionOne :=
            MorphismProperty.of_isPullback_of_descendsAlong h hg
              hf.atWorstNodalOfRelativeDimensionOne } }
  have : MorphismProperty.DescendsAlong (@PrestableFamily : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation ⊓ @QuasiCompact) :=
    by
      apply MorphismProperty.DescendsAlong.of_le
        (Q := (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}))
      intro X Y f h
      exact ⟨h.1.1, h.2⟩
  exact Stacks.Descent.isLocalAtTarget_fppfPrecoverage_of_descendsAlong _

/-- Any target-local, base-change-stable scheme property verified for prestable
families holds on a scheme model of a marked algebraic-space family. -/
private theorem property_of_marked_scheme_model
    (Q : MorphismProperty Scheme.{u}) [Q.IsStableUnderBaseChange]
    [Q.IsLocalAtTarget Scheme.fppfPrecoverage]
    (hQ : ∀ {S : Scheme.{u}} {n : ℕ} (P : PointedPrestableFamily S n), Q P.toBase)
    {S W Z : Scheme.{u}} {n : ℕ} (F : MarkedCurveFamily S n)
    (g : W ⟶ S) (z : Z ⟶ W) (b : yoneda.obj Z ⟶ F.space.left.obj)
    (hb : IsPullback b (yoneda.map z) F.space.hom.hom (yoneda.map g)) : Q z := by
  let q : F.space.left.obj ⟶ yoneda.obj S := F.space.hom.hom
  have hb' : IsPullback b (yoneda.map z) q (yoneda.map g) := hb
  obtain ⟨𝒰, h𝒰⟩ := F.etaleLocally
  have : Scheme.etalePrecoverage.{u}.IsStableUnderBaseChange :=
    @Scheme.instIsStableUnderBaseChangePrecoverageOfIsJointlySurjectivePreservingOfIsStableUnderBaseChange
      @Etale.{u} (Scheme.isJointlySurjectivePreserving _) inferInstance
  have hle : Scheme.etalePrecoverage.{u} ≤ Scheme.fppfPrecoverage :=
    Scheme.precoverage_mono fun _ _ _ _ => ⟨inferInstance, inferInstance⟩
  let 𝒱 : Scheme.Cover Scheme.fppfPrecoverage W :=
    { toPreZeroHypercover := (𝒰.pullback₁ g).toPreZeroHypercover
      mem₀ := hle _ (𝒰.pullback₁ g).mem₀ }
  apply MorphismProperty.IsLocalAtTarget.of_zeroHypercover (P := Q) 𝒱
  intro i
  change 𝒰.I₀ at i
  change Q (pullback.snd z (pullback.fst g (𝒰.f i)))
  obtain ⟨P, e₀, he₀, -⟩ := h𝒰 i
  let e : pullback q (yoneda.map (𝒰.f i)) ≅ yoneda.obj P.total := e₀
  have he : e.hom ≫ yoneda.map P.toBase = pullback.snd q (yoneda.map (𝒰.f i)) := he₀
  have he' : e.inv ≫ pullback.snd q (yoneda.map (𝒰.f i)) =
      yoneda.map P.toBase := by
    rw [← he, e.inv_hom_id_assoc]
  have hP : IsPullback
      (e.inv ≫ pullback.fst q (yoneda.map (𝒰.f i)))
      (yoneda.map P.toBase) q (yoneda.map (𝒰.f i)) := by
    refine IsPullback.of_iso_pullback ⟨?_⟩ e.symm rfl he'
    change (e.inv ≫ pullback.fst _ _) ≫ q = _
    rw [Category.assoc, pullback.condition, ← Category.assoc, he']
  let c := pullback.fst g (𝒰.f i)
  let d := pullback.snd g (𝒰.f i)
  have hbc : yoneda.map c ≫ yoneda.map g = yoneda.map d ≫ yoneda.map (𝒰.f i) := by
    rw [← yoneda.map_comp, ← yoneda.map_comp]
    exact congrArg yoneda.map pullback.condition
  have hZ := ((IsPullback.of_hasPullback z c).map yoneda).paste_horiz hb'
  have hP' := ((IsPullback.of_hasPullback P.toBase d).map yoneda).paste_horiz hP
  rw [← hbc] at hP'
  let e' : yoneda.obj (pullback z c) ≅ yoneda.obj (pullback P.toBase d) :=
    hZ.isoPullback ≪≫ hP'.isoPullback.symm
  let j := yoneda.preimageIso e'
  have hj : j.hom ≫ pullback.snd P.toBase d = pullback.snd z c := by
    apply yoneda.map_injective
    rw [yoneda.map_comp]
    change yoneda.map (yoneda.preimageIso e').hom ≫ _ = _
    rw [Functor.preimageIso_hom, Functor.map_preimage]
    change e'.hom ≫ yoneda.map (pullback.snd P.toBase d) = yoneda.map (pullback.snd z c)
    exact (by
      change (hZ.isoPullback ≪≫ hP'.isoPullback.symm).hom ≫ _ = _
      rw [Iso.trans_hom, Iso.symm_hom, Category.assoc,
        hP'.isoPullback_inv_snd, hZ.isoPullback_hom_snd])
  change Q (pullback.snd z c)
  rw [← hj, Q.cancel_left_of_respectsIso]
  exact Q.pullback_snd P.toBase d (hQ P)

/-- Fppf-local marked models impose any target-local scheme property on an
already given schematic pullback; existence of the schematic pullback is assumed. -/
private theorem property_of_fppf_marked_models
    (Q : MorphismProperty Scheme.{u}) [Q.IsStableUnderBaseChange]
    [Q.IsLocalAtTarget Scheme.fppfPrecoverage]
    (hQ : ∀ {S : Scheme.{u}} {n : ℕ} (P : PointedPrestableFamily S n), Q P.toBase)
    {n : ℕ} {T : Scheme.{u}} {ι : Type v} {U : ι → Scheme.{u}}
    (f : ∀ i, U i ⟶ T) (hcover : Sieve.ofArrows U f ∈ Scheme.fppfTopology T)
    (X : SchemePresheaf.{u}) (π : X ⟶ yoneda.obj T)
    (F : ∀ i, MarkedCurveFamily (U i) n) (a : ∀ i, (F i).space.left.obj ⟶ X)
    (ha : ∀ i, IsPullback (a i) (F i).space.hom.hom π (yoneda.map (f i)))
    {W Z : Scheme.{u}} (w : W ⟶ T) (z : Z ⟶ W) (b : yoneda.obj Z ⟶ X)
    (hb : IsPullback b (yoneda.map z) π (yoneda.map w)) : Q z := by
  have : Scheme.fppfPrecoverage.{u}.HasIsos := Scheme.hasIsos_fppfPrecoverage
  have hcov := Scheme.fppfTopology.pullback_stable w hcover
  rw [Scheme.fppfTopology, Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition]
    at hcov
  obtain ⟨R, hR, hRle⟩ := hcov
  rw [Precoverage.mem_iff_exists_zeroHypercover] at hR
  obtain ⟨𝒞, rfl⟩ := hR
  apply MorphismProperty.IsLocalAtTarget.of_zeroHypercover (P := Q) 𝒞
  intro k
  have hk := hRle _ _ (Presieve.ofArrows.mk k)
  change Sieve.ofArrows U f (𝒞.f k ≫ w) at hk
  obtain ⟨i, g, hg⟩ := (Sieve.mem_ofArrows_iff U f _).mp hk
  have hrect := ((IsPullback.of_hasPullback z (𝒞.f k)).map yoneda).paste_horiz hb
  rw [← yoneda.map_comp, hg, yoneda.map_comp] at hrect
  exact property_of_marked_scheme_model Q hQ (F i) g (pullback.snd z (𝒞.f k)) _
    (IsPullback.of_right' hrect (ha i))

/-- Descent of prestability and the marking conditions to a scheme model already
given by a cartesian square. There is no existence assertion for a scheme model:
the proof must descend nodality, geometric connectedness, properness and flatness,
and transport the given markings by Yoneda. The base change W -> T is arbitrary. -/
@[blueprint "prestable_scheme_model_descent"]
theorem prestable_scheme_model_descent {n : ℕ} {T : Scheme.{u}} {ι : Type v}
    {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ T)
    (hcover : Sieve.ofArrows U f ∈ Scheme.fppfTopology T)
    (X : SchemePresheaf.{u}) (π : X ⟶ yoneda.obj T) (s : Fin n → (yoneda.obj T ⟶ X))
    (hs : ∀ j, s j ≫ π = 𝟙 _) (F : ∀ i, MarkedCurveFamily (U i) n)
    (a : ∀ i, (F i).space.left.obj ⟶ X)
    (ha : ∀ i, IsPullback (a i) (F i).space.hom.hom π (yoneda.map (f i)))
    (ha_marking : ∀ i j, ((F i).marking j).hom ≫ a i = yoneda.map (f i) ≫ s j)
    {W Z : Scheme.{u}} (w : W ⟶ T) (z : Z ⟶ W) (b : yoneda.obj Z ⟶ X)
    (hb : IsPullback b (yoneda.map z) π (yoneda.map w)) :
    ∃ hpre : PrestableFamily z, letI := hpre
      ∃ σ : Fin n → (W ⟶ Z), (∀ j, σ j ≫ z = 𝟙 W) ∧
        (Pairwise fun i j => Disjoint (Set.range (σ i)) (Set.range (σ j))) ∧
        (∀ j, Set.range (σ j) ⊆ z.smoothLocus) ∧
        ∀ j, yoneda.map (σ j) ≫ b = yoneda.map w ≫ s j := by
  have : MorphismProperty.IsLocalAtTarget (@PrestableFamily : MorphismProperty Scheme.{u})
      Scheme.fppfPrecoverage := prestableFamily_isLocalAtTarget_fppf
  have hpre : PrestableFamily z := property_of_fppf_marked_models @PrestableFamily
    (fun P => P.prestableFamily) f hcover X π F a ha w z b hb
  have : PrestableFamily z := hpre
  have hsec (j : Fin n) : (yoneda.map w ≫ s j) ≫ π = 𝟙 _ ≫ yoneda.map w := by
    rw [Category.assoc, hs, Category.comp_id, Category.id_comp]
  let σ : Fin n → (W ⟶ Z) := fun j => yoneda.preimage
    (hb.lift (yoneda.map w ≫ s j) (𝟙 _) (hsec j))
  have hσmap (j : Fin n) : yoneda.map (σ j) =
      hb.lift (yoneda.map w ≫ s j) (𝟙 _) (hsec j) := yoneda.map_preimage _
  have hσ : ∀ j, σ j ≫ z = 𝟙 W := by
    intro j
    apply yoneda.map_injective
    rw [yoneda.map_comp, hσmap, hb.lift_snd, yoneda.map_id]
  have hmark : ∀ j, yoneda.map (σ j) ≫ b = yoneda.map w ≫ s j := by
    intro j
    rw [hσmap, hb.lift_fst]
  obtain ⟨hdisj, hsm⟩ := marking_geometry_of_fppf_models f hcover X π s hs F a ha
    ha_marking w z b hb σ hσ hmark
  exact ⟨hpre, σ, hσ, hdisj, hsm, hmark⟩

end HodgeAtoms.Stack
