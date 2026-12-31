module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_finite_glue
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import StacksFrontier.AlgebraicGeometry.Pushout.Gluing
public import StacksFrontier.AlgebraicGeometry.Pushout.Separation
public import StacksFrontier.AlgebraicGeometry.Pushout.FiniteType
public import StacksFrontier.AlgebraicGeometry.Pushout.FlatSectionsDescent
public import StacksFrontier.AlgebraicGeometry.Pushout.Dominant
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.SmoothAtIso
import Hironaka.Resolution.Algebraic.Wlo05.EmbeddedFunctorSplit
import Mathlib.AlgebraicGeometry.PullbackCarrier
import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Coproduct
import StacksFrontier.AlgebraicGeometry.Morphisms.ProperCoproduct
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.GeometricFibres
import TauCeti.AlgebraicGeometry.Limits.Coproduct
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_group_quotient.exists_finite_space_quotient.etale_slice_cover.section_closed_of_separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.pushout_basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.pushout_nodal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.h1_pieces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.two_colour_pushout
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.glued_over_field

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- Properness of the structure morphism of a pushout of a closed immersion and an integral
morphism, when the two pieces are proper over the base and the base is locally Noetherian. -/
theorem isProper_pushoutToBase
    (s : Stacks.AlgebraicGeometry.PushoutAlongClosedImmersionAndIntegralSituation.{u})
    [IsLocallyNoetherian s.S] [IsProper s.pX] [IsSeparated s.pY]
    [LocallyOfFiniteType s.pY] [UniversallyClosed s.pY] [LocallyOfFiniteType s.pZ]
    [AlgebraicGeometry.IsSchemeTheoreticallyDominant s.j] :
    IsProper (Stacks.AlgebraicGeometry.pushoutToBase s) := by
  have hs : IsPushout s.i s.j (Stacks.AlgebraicGeometry.pushoutInl s)
      (Stacks.AlgebraicGeometry.pushoutInr s) :=
    (Stacks.AlgebraicGeometry.pushoutAlongClosedImmersionAndIntegral s).isPushout
  have hinl : Stacks.AlgebraicGeometry.pushoutInl s ≫ Stacks.AlgebraicGeometry.pushoutToBase s =
      s.pX := hs.inl_desc s.pX s.pY (by rw [s.i_over, s.j_over])
  have hinr : Stacks.AlgebraicGeometry.pushoutInr s ≫ Stacks.AlgebraicGeometry.pushoutToBase s =
      s.pY := hs.inr_desc s.pX s.pY (by rw [s.i_over, s.j_over])
  have hsep : IsSeparated (Stacks.AlgebraicGeometry.pushoutToBase s) :=
    Stacks.AlgebraicGeometry.pushoutToBase_isSeparated s
  have hlf : LocallyOfFiniteType (Stacks.AlgebraicGeometry.pushoutToBase s) :=
    Stacks.AlgebraicGeometry.pushoutToBase_locallyOfFiniteType s
  have huc : UniversallyClosed (Stacks.AlgebraicGeometry.pushoutToBase s) := by
    have h1 : UniversallyClosed (Stacks.AlgebraicGeometry.pushoutInl s ≫
        Stacks.AlgebraicGeometry.pushoutToBase s) := by
      rw [hinl]
      exact (inferInstance : UniversallyClosed s.pX)
    have h2 : UniversallyClosed (Stacks.AlgebraicGeometry.pushoutInr s ≫
        Stacks.AlgebraicGeometry.pushoutToBase s) := by
      rw [hinr]
      exact (inferInstance : UniversallyClosed s.pY)
    haveI := h1
    haveI := h2
    exact Stacks.AlgebraicGeometry.universallyClosed_of_jointly_surjective
      (Stacks.AlgebraicGeometry.pushoutInl s) (Stacks.AlgebraicGeometry.pushoutInr s)
      (Stacks.AlgebraicGeometry.pushoutToBase s)
      (fun x => Or.inl ((Stacks.AlgebraicGeometry.pushoutInl_surjective (s := s)).surj x))
  haveI : IsSeparated (Stacks.AlgebraicGeometry.pushoutToBase s) := hsep
  haveI : UniversallyClosed (Stacks.AlgebraicGeometry.pushoutToBase s) := huc
  haveI : LocallyOfFiniteType (Stacks.AlgebraicGeometry.pushoutToBase s) := hlf
  exact IsProper.mk

/-- Gluing a nonempty finite collection of prestable families of genus zero along pairs of
sections in their smooth loci, with the sections of distinct pairs disjoint at each component,
along a connected forest pattern, gives a prestable family of genus zero. The glued family is
described by its universal property for maps out of the components. A smooth point of a
component away from the glued sections stays smooth, and two points of components agree in
the glued family only if they are equal or are the two sides of a glued pair. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable"]
theorem gluePrestableGenusZero {S : Scheme.{u}} {m : ℕ} (X : Fin m → Scheme.{u})
    (π : ∀ i, X i ⟶ S) [∀ i, PrestableFamily (π i)] (hgen : ∀ i, GenusZero (π i))
    (hm : Nonempty (Fin m))
    {W : Type u} (src tgt : W → Fin m)
    (s : ∀ w, S ⟶ X (src w)) (t : ∀ w, S ⟶ X (tgt w))
    (hs : ∀ w, s w ≫ π (src w) = 𝟙 S) (ht : ∀ w, t w ≫ π (tgt w) = 𝟙 S)
    [∀ w, IsClosedImmersion (s w)] [∀ w, IsClosedImmersion (t w)]
    (hsmooth : ∀ w, Set.range (s w) ⊆ (π (src w)).smoothLocus ∧
      Set.range (t w) ⊆ (π (tgt w)).smoothLocus)
    (hdisj :
      (∀ (i : Fin m) (w w' : W) (hw : src w = i) (hw' : src w' = i), w ≠ w' →
        Disjoint (Set.range (s w ≫ eqToHom (congrArg X hw)))
          (Set.range (s w' ≫ eqToHom (congrArg X hw')))) ∧
      (∀ (i : Fin m) (w w' : W) (hw : src w = i) (hw' : tgt w' = i),
        Disjoint (Set.range (s w ≫ eqToHom (congrArg X hw)))
          (Set.range (t w' ≫ eqToHom (congrArg X hw')))) ∧
      (∀ (i : Fin m) (w w' : W) (hw : tgt w = i) (hw' : src w' = i),
        Disjoint (Set.range (t w ≫ eqToHom (congrArg X hw)))
          (Set.range (s w' ≫ eqToHom (congrArg X hw')))) ∧
      (∀ (i : Fin m) (w w' : W) (hw : tgt w = i) (hw' : tgt w' = i), w ≠ w' →
        Disjoint (Set.range (t w ≫ eqToHom (congrArg X hw)))
          (Set.range (t w' ≫ eqToHom (congrArg X hw')))))
    (hconn : ∀ i j : Fin m, Relation.ReflTransGen
      (fun a b => ∃ w, (src w = a ∧ tgt w = b) ∨ (src w = b ∧ tgt w = a)) i j)
    (htree : ∀ (κ : Type u) [Field κ] (b : W → κ),
      ∃ a : Fin m → κ, ∀ w, a (src w) - a (tgt w) = b w)
    (Q : Scheme.{u}) (πQ : Q ⟶ S) (ι : ∀ i, X i ⟶ Q)
    (hover : ∀ i, ι i ≫ πQ = π i)
    (hident : ∀ w, s w ≫ ι (src w) = t w ≫ ι (tgt w))
    (hdesc : ∀ (Z : Scheme.{u}) (f : ∀ i, X i ⟶ Z),
      (∀ w, s w ≫ f (src w) = t w ≫ f (tgt w)) → ∃ φ : Q ⟶ Z, ∀ i, ι i ≫ φ = f i)
    (hunique : ∀ (Z : Scheme.{u}) (φ ψ : Q ⟶ Z),
      (∀ i, ι i ≫ φ = ι i ≫ ψ) → φ = ψ) :
    PrestableFamily πQ ∧ GenusZero πQ ∧
    (∀ [LocallyOfFinitePresentation πQ] (i : Fin m) (x : X i), x ∈ (π i).smoothLocus →
      (∀ w (hw : src w = i) (s0 : S), x ≠ (s w ≫ eqToHom (congrArg X hw)) s0) →
      (∀ w (hw : tgt w = i) (s0 : S), x ≠ (t w ≫ eqToHom (congrArg X hw)) s0) →
      ι i x ∈ πQ.smoothLocus) ∧
    (∀ (i j : Fin m) (x : X i) (y : X j), ι i x = ι j y →
      (∃ h : i = j, y = eqToHom (congrArg X h) x) ∨
      (∃ (w : W) (hw1 : src w = i) (hw2 : tgt w = j) (s0 : S),
        x = (s w ≫ eqToHom (congrArg X hw1)) s0 ∧
        y = (t w ≫ eqToHom (congrArg X hw2)) s0) ∨
      (∃ (w : W) (hw1 : tgt w = i) (hw2 : src w = j) (s0 : S),
        x = (t w ≫ eqToHom (congrArg X hw1)) s0 ∧
        y = (s w ≫ eqToHom (congrArg X hw2)) s0)) := by
  classical
  -- `htree` forces the two ends of every pair to be different components, and the set of
  -- pairs to be finite: a labelling with prescribed differences cannot exist otherwise.
  have hne : ∀ w : W, src w ≠ tgt w := by
    intro w hw
    obtain ⟨a, ha⟩ := htree (ULift.{u} ℚ)
      (fun v => if v = w then ULift.up (1 : ℚ) else ULift.up (0 : ℚ))
    have h1 := ha w
    rw [hw, sub_self, if_pos rfl] at h1
    exact zero_ne_one (ULift.up.inj h1)
  have hfinW : Finite W := by
    refine Finite.of_injective (fun w : W => (src w, tgt w)) ?_
    intro w w' hww
    by_contra hne'
    obtain ⟨a, ha⟩ := htree (ULift.{u} ℚ)
      (fun v => if v = w then ULift.up (1 : ℚ) else ULift.up (0 : ℚ))
    have h1 := ha w
    have h2 := ha w'
    rw [if_pos rfl] at h1
    rw [if_neg (fun h => hne' h.symm)] at h2
    rw [(Prod.mk.inj hww).1, (Prod.mk.inj hww).2] at h1
    exact zero_ne_one (ULift.up.inj (h1.symm.trans h2)).symm
  -- The concrete quotient of `finiteGlueQuotient`, with the same universal property as `Q`.
  haveI : Finite W := hfinW
  obtain ⟨Q₂, πQ₂, ι₂, hι₂closed, hover₂, hident₂, huniq₂, hdesc₂, hbc₂⟩ :=
    finiteGlueQuotient X π src tgt s t hs ht hne hdisj
  -- `Q` and `Q₂` are both the colimit, hence canonically isomorphic.
  obtain ⟨φ, hφ⟩ := hdesc Q₂ ι₂ hident₂
  obtain ⟨ψ, hψ⟩ := hdesc₂ Q ι hident
  have hφψ : φ ≫ ψ = 𝟙 Q :=
    hunique Q (φ ≫ ψ) (𝟙 Q)
      (fun i => by rw [← Category.assoc, hφ i, hψ i, Category.comp_id])
  have hψφ : ψ ≫ φ = 𝟙 Q₂ :=
    huniq₂ Q₂ (ψ ≫ φ) (𝟙 Q₂)
      (fun i => by rw [← Category.assoc, hψ i, hφ i, Category.comp_id])
  haveI : IsIso φ := ⟨ψ, hφψ, hψφ⟩
  have hπQ : πQ = φ ≫ πQ₂ :=
    hunique S πQ (φ ≫ πQ₂)
      (fun i => by rw [← Category.assoc, hφ i, hover₂ i, hover i])
  -- The first two clauses: prestability and genus zero transfer along the isomorphism.
  have hprest : PrestableFamily πQ ↔ PrestableFamily πQ₂ := by
    rw [hπQ]
    exact CategoryTheory.MorphismProperty.cancel_left_of_respectsIso
      (@TauCeti.AlgebraicGeometry.PrestableFamily.{u}) φ πQ₂
  have hgenIso : GenusZero πQ ↔ GenusZero πQ₂ := by
    have forward : ∀ {X₀ X₁ : Scheme.{u}} (f : X₀ ⟶ S) (f' : X₁ ⟶ S) (e : X₀ ⟶ X₁)
        [IsIso e], e ≫ f' = f → GenusZero f → GenusZero f' := by
      intro X₀ X₁ f f' e _ he h K _ _ g
      let ψe : pullback f g ⟶ pullback f' g :=
        pullback.lift (pullback.fst f g ≫ e) (pullback.snd f g)
          (by rw [Category.assoc, he, pullback.condition])
      let ψe' : pullback f' g ⟶ pullback f g :=
        pullback.lift (pullback.fst f' g ≫ inv e) (pullback.snd f' g)
          (by
            rw [← he]
            simp only [Category.assoc, IsIso.inv_hom_id_assoc]
            exact pullback.condition)
      have h1 : ψe ≫ ψe' = 𝟙 _ := by
        dsimp only [ψe, ψe']
        apply pullback.hom_ext <;> simp
      have h2 : ψe' ≫ ψe = 𝟙 _ := by
        dsimp only [ψe, ψe']
        apply pullback.hom_ext <;> simp
      have : IsIso ψe := ⟨ψe', h1, h2⟩
      exact h1Pieces_B1 ψe (pullback.snd f' g) (h K g)
    have : IsIso ψ := ⟨φ, hψφ, hφψ⟩
    exact ⟨forward πQ πQ₂ φ hπQ.symm,
      forward πQ₂ πQ ψ (by rw [hπQ, ← Category.assoc, hψφ, Category.id_comp])⟩
  -- Unpack `hdisj` into equalities in `Σ i, X i` and construct the two-coloured pushout of `Q₂`.
  have hcast_heq : ∀ {a b : Fin m} (h : a = b) (x : X a) (y : X b),
      HEq x y → (eqToHom (congrArg X h)) x = y := by
    intro a b h x y hh
    subst h
    rw [eq_of_heq hh]
    simp
  have hcast_id : ∀ {a : Fin m} (h : a = a) (z : X a),
      (eqToHom (congrArg X h)) z = z := by
    intro a h z
    cases h
    rw [eqToHom_refl]
    rfl
  have hsigma : ∀ {a b : Fin m} {x : X a} {y : X b},
      (⟨b, y⟩ : Σ i, X i) = ⟨a, x⟩ →
      ∃ h : a = b, y = eqToHom (congrArg X h) x := by
    intro a b x y hxy
    obtain ⟨h, hh⟩ := Sigma.mk.inj_iff.mp hxy
    subst h
    exact ⟨rfl, by rw [eq_of_heq hh]; simp⟩
  have hss : ∀ w w' (p p' : S),
      (⟨src w, s w p⟩ : Σ i, X i) = ⟨src w', s w' p'⟩ → w = w' := by
    intro w w' p p' h
    obtain ⟨hw, hh⟩ := Sigma.mk.inj_iff.mp h
    have hpts : eqToHom (congrArg X hw) (s w p) = s w' p' := hcast_heq hw _ _ hh
    by_contra hne'
    have hd := Set.disjoint_left.mp (hdisj.1 (src w') w w' hw rfl hne')
    exact hd ⟨p, hpts⟩ ⟨p', by rw [Scheme.Hom.comp_apply]; exact hcast_id rfl _⟩
  have htt : ∀ w w' (p p' : S),
      (⟨tgt w, t w p⟩ : Σ i, X i) = ⟨tgt w', t w' p'⟩ → w = w' := by
    intro w w' p p' h
    obtain ⟨hw, hh⟩ := Sigma.mk.inj_iff.mp h
    have hpts : eqToHom (congrArg X hw) (t w p) = t w' p' := hcast_heq hw _ _ hh
    by_contra hne'
    have hd := Set.disjoint_left.mp (hdisj.2.2.2 (tgt w') w w' hw rfl hne')
    exact hd ⟨p, hpts⟩ ⟨p', by rw [Scheme.Hom.comp_apply]; exact hcast_id rfl _⟩
  have hst : ∀ w w' (p p' : S),
      (⟨src w, s w p⟩ : Σ i, X i) ≠ ⟨tgt w', t w' p'⟩ := by
    intro w w' p p' h
    obtain ⟨hw, hh⟩ := Sigma.mk.inj_iff.mp h
    have hpts : eqToHom (congrArg X hw) (s w p) = t w' p' := hcast_heq hw _ _ hh
    have hd := Set.disjoint_left.mp (hdisj.2.1 (tgt w') w w' hw rfl)
    exact hd ⟨p, hpts⟩ ⟨p', by rw [Scheme.Hom.comp_apply]; exact hcast_id rfl _⟩
  obtain ⟨c, hc⟩ := twoColourPushout_C0 src tgt htree
  obtain ⟨σ, hσclosed, hpo, hσ_src, hσ_tgt⟩ :=
    twoColourPushout_C1 X src tgt s t c hc hss htt hst Q₂ ι₂ hident₂ hdesc₂ huniq₂
  have : IsClosedImmersion (σ true) := hσclosed true
  have : IsClosedImmersion (σ false) := hσclosed false
  obtain ⟨ha_closed, hb_closed, hpb, _⟩ := pushoutBasic_A4 (S := S) hpo
  let a : (∐ fun k : {k : Fin m // c k = true} => X k.1) ⟶ Q₂ := Sigma.desc fun k => ι₂ k.1
  let b : (∐ fun k : {k : Fin m // c k = false} => X k.1) ⟶ Q₂ := Sigma.desc fun k => ι₂ k.1
  have : IsClosedImmersion a := ha_closed
  have : IsClosedImmersion b := hb_closed
  have ha_π : a ≫ πQ₂ = Sigma.desc fun k : {k : Fin m // c k = true} => π k.1 := by
    apply Sigma.hom_ext
    intro k
    dsimp only [a]
    rw [← Category.assoc, Sigma.ι_comp_desc, hover₂ k.1, Sigma.ι_comp_desc]
  have hb_π : b ≫ πQ₂ = Sigma.desc fun k : {k : Fin m // c k = false} => π k.1 := by
    apply Sigma.hom_ext
    intro k
    dsimp only [b]
    rw [← Category.assoc, Sigma.ι_comp_desc, hover₂ k.1, Sigma.ι_comp_desc]
  have hπ_lfp : ∀ i, LocallyOfFinitePresentation (π i) := fun i => by
    have : SyntomicOfRelativeDimension 1 (π i) :=
      (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := π i)).syntomic
    exact SyntomicOfRelativeDimension.locallyOfFinitePresentation 1 (π i)
  have hXnodal : AtWorstNodalOfRelativeDimensionOne (a ≫ πQ₂) := by
    rw [ha_π]
    exact IsZariskiLocalAtSource.sigmaDesc (P := @AtWorstNodalOfRelativeDimensionOne.{u})
      (fun k => PrestableFamily.atWorstNodalOfRelativeDimensionOne)
  have hYnodal : AtWorstNodalOfRelativeDimensionOne (b ≫ πQ₂) := by
    rw [hb_π]
    exact IsZariskiLocalAtSource.sigmaDesc (P := @AtWorstNodalOfRelativeDimensionOne.{u})
      (fun k => PrestableFamily.atWorstNodalOfRelativeDimensionOne)
  have : SyntomicOfRelativeDimension 1 (a ≫ πQ₂) := hXnodal.syntomic
  have : SyntomicOfRelativeDimension 1 (b ≫ πQ₂) := hYnodal.syntomic
  have : LocallyOfFinitePresentation (a ≫ πQ₂) :=
    SyntomicOfRelativeDimension.locallyOfFinitePresentation 1 (a ≫ πQ₂)
  have : LocallyOfFinitePresentation (b ≫ πQ₂) :=
    SyntomicOfRelativeDimension.locallyOfFinitePresentation 1 (b ≫ πQ₂)
  have hfib : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
      ConnectedSpace ↥(pullback πQ₂ g) ∧
      Subsingleton
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
          (SheafOfModules.unit (pullback πQ₂ g).ringCatSheaf) 1) := by
    intro K _ _ g
    let Xg : Fin m → Scheme.{u} := fun i => pullback (π i) g
    let πg : ∀ i, Xg i ⟶ Spec (.of K) := fun i => pullback.snd (π i) g
    let sg : ∀ w, Spec (.of K) ⟶ Xg (src w) := fun w =>
      pullback.lift (g ≫ s w) (𝟙 _) (by rw [Category.assoc, hs w, Category.comp_id, Category.id_comp])
    let tg : ∀ w, Spec (.of K) ⟶ Xg (tgt w) := fun w =>
      pullback.lift (g ≫ t w) (𝟙 _) (by rw [Category.assoc, ht w, Category.comp_id, Category.id_comp])
    let ιg : ∀ i, Xg i ⟶ pullback πQ₂ g := fun i =>
      pullback.lift (pullback.fst (π i) g ≫ ι₂ i) (pullback.snd (π i) g)
        (by rw [Category.assoc, hover₂ i, pullback.condition])
    have : ∀ w, IsClosedImmersion (sg w) := fun w =>
      isClosedImmersion_of_isSeparated_section (πg (src w)) (sg w) (pullback.lift_snd _ _ _)
    have : ∀ w, IsClosedImmersion (tg w) := fun w =>
      isClosedImmersion_of_isSeparated_section (πg (tgt w)) (tg w) (pullback.lift_snd _ _ _)
    have hproj : ∀ {i j : Fin m} {x : Xg i} {y : Xg j},
        (⟨i, x⟩ : Σ k, Xg k) = ⟨j, y⟩ →
        (⟨i, pullback.fst (π i) g x⟩ : Σ k, X k) = ⟨j, pullback.fst (π j) g y⟩ := by
      intro i j x y h
      cases h
      rfl
    have hss_g : ∀ w w' (p p' : Spec (.of K)),
        (⟨src w, sg w p⟩ : Σ i, Xg i) = ⟨src w', sg w' p'⟩ → w = w' := by
      intro w w' p p' h
      have h' := hproj h
      have h1 : pullback.fst (π (src w)) g (sg w p) = s w (g p) := by
        rw [← Scheme.Hom.comp_apply, pullback.lift_fst, Scheme.Hom.comp_apply]
      have h2 : pullback.fst (π (src w')) g (sg w' p') = s w' (g p') := by
        rw [← Scheme.Hom.comp_apply, pullback.lift_fst, Scheme.Hom.comp_apply]
      rw [h1, h2] at h'
      exact hss w w' (g p) (g p') h'
    have htt_g : ∀ w w' (p p' : Spec (.of K)),
        (⟨tgt w, tg w p⟩ : Σ i, Xg i) = ⟨tgt w', tg w' p'⟩ → w = w' := by
      intro w w' p p' h
      have h' := hproj h
      have h1 : pullback.fst (π (tgt w)) g (tg w p) = t w (g p) := by
        rw [← Scheme.Hom.comp_apply, pullback.lift_fst, Scheme.Hom.comp_apply]
      have h2 : pullback.fst (π (tgt w')) g (tg w' p') = t w' (g p') := by
        rw [← Scheme.Hom.comp_apply, pullback.lift_fst, Scheme.Hom.comp_apply]
      rw [h1, h2] at h'
      exact htt w w' (g p) (g p') h'
    have hst_g : ∀ w w' (p p' : Spec (.of K)),
        (⟨src w, sg w p⟩ : Σ i, Xg i) ≠ ⟨tgt w', tg w' p'⟩ := by
      intro w w' p p' h
      have h' := hproj h
      have h1 : pullback.fst (π (src w)) g (sg w p) = s w (g p) := by
        rw [← Scheme.Hom.comp_apply, pullback.lift_fst, Scheme.Hom.comp_apply]
      have h2 : pullback.fst (π (tgt w')) g (tg w' p') = t w' (g p') := by
        rw [← Scheme.Hom.comp_apply, pullback.lift_fst, Scheme.Hom.comp_apply]
      rw [h1, h2] at h'
      exact hst w w' (g p) (g p') h'
    have hXconn_g : ∀ i, ConnectedSpace ↥(Xg i) := fun i =>
      (Stacks.AlgebraicGeometry.geometricallyConnected_iff_forall_isAlgClosed (π i)).mp
        inferInstance K g
    have hident_g : ∀ w, sg w ≫ ιg (src w) = tg w ≫ ιg (tgt w) := by
      intro w
      apply pullback.hom_ext
      · dsimp only [sg, tg, ιg]
        simp [hident₂ w]
      · dsimp only [sg, tg, ιg]
        simp
    obtain ⟨huniq_g, hdesc_g⟩ := hbc₂ (Spec (.of K)) g sg tg
      (fun w => pullback.lift_fst _ _ _) (fun w => pullback.lift_fst _ _ _)
      (fun w => pullback.lift_snd _ _ _) (fun w => pullback.lift_snd _ _ _)
      ιg (fun i => pullback.lift_fst _ _ _) (fun i => pullback.lift_snd _ _ _)
    exact gluedOverField_D1 Xg πg hm src tgt sg tg
      (fun w => pullback.lift_snd _ _ _) (fun w => pullback.lift_snd _ _ _)
      hss_g htt_g hst_g hconn htree hXconn_g (fun i => hgen i K g)
      (pullback πQ₂ g) (pullback.snd πQ₂ g) ιg
      (fun i => pullback.lift_snd _ _ _) hident_g hdesc_g huniq_g
  -- The remaining statement for the concrete quotient `Q₂`, which additionally comes with
  -- closed immersions of the components and the base-change universal property.
  have k1 : PrestableFamily πQ₂ := by
    have hσ_eq : σ true ≫ a ≫ πQ₂ = Sigma.desc fun _ : W => 𝟙 S := by
      apply Sigma.hom_ext
      intro w
      rw [← Category.assoc]
      cases hsrc : c (src w)
      · have htgt : c (tgt w) = true := by rw [hc w, hsrc]; rfl
        rw [hσ_tgt true w htgt, Category.assoc, ha_π, Sigma.ι_comp_desc, ht w, Sigma.ι_comp_desc]
      · rw [hσ_src true w hsrc, Category.assoc, ha_π, Sigma.ι_comp_desc, hs w, Sigma.ι_comp_desc]
    have : Etale (σ true ≫ a ≫ πQ₂) := by
      rw [hσ_eq]
      exact IsZariskiLocalAtSource.sigmaDesc (P := @Etale.{u}) (fun _ => inferInstance)
    have : PureRelativeDimension 1 (a ≫ πQ₂) :=
      PureRelativeDimension.of_syntomicOfRelativeDimension _
    have : PureRelativeDimension 1 (b ≫ πQ₂) :=
      PureRelativeDimension.of_syntomicOfRelativeDimension _
    have hVX_sub : Set.range (σ true) ⊆ ((a ≫ πQ₂).smoothLocus : Set _) := by
      rintro _ ⟨z, rfl⟩
      obtain ⟨w, p0, rfl⟩ := TauCeti.AlgebraicGeometry.sigmaι_jointly_surjective (fun _ : W => S) z
      rw [← Scheme.Hom.comp_apply]
      cases hsrc : c (src w)
      · have htgt : c (tgt w) = true := by rw [hc w, hsrc]; rfl
        rw [hσ_tgt true w htgt, Scheme.Hom.comp_apply]
        change t w p0 ∈
          Sigma.ι (fun k : {k : Fin m // c k = true} => X k.1) ⟨tgt w, htgt⟩ ⁻¹ᵁ
            (a ≫ πQ₂).smoothLocus
        rw [Scheme.Hom.preimage_smoothLocus_eq]
        have hcomp :
            Sigma.ι (fun k : {k : Fin m // c k = true} => X k.1) ⟨tgt w, htgt⟩ ≫ a ≫ πQ₂ =
              π (tgt w) := by
          rw [ha_π, Sigma.ι_comp_desc]
        have : LocallyOfFinitePresentation (π (tgt w)) := hπ_lfp (tgt w)
        rw [Hironaka.Resolution.smoothLocus_congr hcomp]
        exact (hsmooth w).2 ⟨p0, rfl⟩
      · rw [hσ_src true w hsrc, Scheme.Hom.comp_apply]
        change s w p0 ∈
          Sigma.ι (fun k : {k : Fin m // c k = true} => X k.1) ⟨src w, hsrc⟩ ⁻¹ᵁ
            (a ≫ πQ₂).smoothLocus
        rw [Scheme.Hom.preimage_smoothLocus_eq]
        have hcomp :
            Sigma.ι (fun k : {k : Fin m // c k = true} => X k.1) ⟨src w, hsrc⟩ ≫ a ≫ πQ₂ =
              π (src w) := by
          rw [ha_π, Sigma.ι_comp_desc]
        have : LocallyOfFinitePresentation (π (src w)) := hπ_lfp (src w)
        rw [Hironaka.Resolution.smoothLocus_congr hcomp]
        exact (hsmooth w).1 ⟨p0, rfl⟩
    have hVY_sub : Set.range (σ false) ⊆ ((b ≫ πQ₂).smoothLocus : Set _) := by
      rintro _ ⟨z, rfl⟩
      obtain ⟨w, p0, rfl⟩ := TauCeti.AlgebraicGeometry.sigmaι_jointly_surjective (fun _ : W => S) z
      rw [← Scheme.Hom.comp_apply]
      cases hsrc : c (src w)
      · rw [hσ_src false w hsrc, Scheme.Hom.comp_apply]
        change s w p0 ∈
          Sigma.ι (fun k : {k : Fin m // c k = false} => X k.1) ⟨src w, hsrc⟩ ⁻¹ᵁ
            (b ≫ πQ₂).smoothLocus
        rw [Scheme.Hom.preimage_smoothLocus_eq]
        have hcomp :
            Sigma.ι (fun k : {k : Fin m // c k = false} => X k.1) ⟨src w, hsrc⟩ ≫ b ≫ πQ₂ =
              π (src w) := by
          rw [hb_π, Sigma.ι_comp_desc]
        have : LocallyOfFinitePresentation (π (src w)) := hπ_lfp (src w)
        rw [Hironaka.Resolution.smoothLocus_congr hcomp]
        exact (hsmooth w).1 ⟨p0, rfl⟩
      · have htgt : c (tgt w) = false := by rw [hc w, hsrc]; rfl
        rw [hσ_tgt false w htgt, Scheme.Hom.comp_apply]
        change t w p0 ∈
          Sigma.ι (fun k : {k : Fin m // c k = false} => X k.1) ⟨tgt w, htgt⟩ ⁻¹ᵁ
            (b ≫ πQ₂).smoothLocus
        rw [Scheme.Hom.preimage_smoothLocus_eq]
        have hcomp :
            Sigma.ι (fun k : {k : Fin m // c k = false} => X k.1) ⟨tgt w, htgt⟩ ≫ b ≫ πQ₂ =
              π (tgt w) := by
          rw [hb_π, Sigma.ι_comp_desc]
        have : LocallyOfFinitePresentation (π (tgt w)) := hπ_lfp (tgt w)
        rw [Hironaka.Resolution.smoothLocus_congr hcomp]
        exact (hsmooth w).2 ⟨p0, rfl⟩
    have hQ₂nodal : AtWorstNodalOfRelativeDimensionOne πQ₂ :=
      pushoutNodal_A5 hpo πQ₂ hXnodal hYnodal
        (a ≫ πQ₂).smoothLocus hVX_sub inferInstance
        (b ≫ πQ₂).smoothLocus hVY_sub inferInstance
    have : SyntomicOfRelativeDimension 1 πQ₂ := hQ₂nodal.syntomic
    have : LocallyOfFinitePresentation πQ₂ :=
      SyntomicOfRelativeDimension.locallyOfFinitePresentation 1 πQ₂
    have : IsProper (a ≫ πQ₂) := by
      rw [ha_π]
      exact Stacks.AlgebraicGeometry.isProper_sigmaDesc _
    have : IsProper (b ≫ πQ₂) := by
      rw [hb_π]
      exact Stacks.AlgebraicGeometry.isProper_sigmaDesc _
    have : IsProper πQ₂ := A6 (S := S) hpo πQ₂
    have : GeometricallyConnected πQ₂ :=
      (Stacks.AlgebraicGeometry.geometricallyConnected_iff_forall_isAlgClosed πQ₂).mpr
        (fun K _ _ g => (hfib K g).1)
    exact ⟨hQ₂nodal⟩
  have k2 : GenusZero πQ₂ := fun K _ _ g => (hfib K g).2
  have k3 : ∀ [LocallyOfFinitePresentation πQ₂] (i : Fin m) (x : X i),
      x ∈ (π i).smoothLocus →
      (∀ w (hw : src w = i) (s0 : S), x ≠ (s w ≫ eqToHom (congrArg X hw)) s0) →
      (∀ w (hw : tgt w = i) (s0 : S), x ≠ (t w ≫ eqToHom (congrArg X hw)) s0) →
      ι₂ i x ∈ πQ₂.smoothLocus := by
    intro _ i x hx h1 h2
    have hlift : ∀ {b0 : Bool} {k₁ k₂ : {k : Fin m // c k = b0}} {x₁ : X k₁.1} {x₂ : X k₂.1},
        (⟨k₁, x₁⟩ : Σ k : {k : Fin m // c k = b0}, X k.1) = ⟨k₂, x₂⟩ →
        (⟨k₁.1, x₁⟩ : Σ k : Fin m, X k) = ⟨k₂.1, x₂⟩ := by
      rintro b0 ⟨i₁, h₁⟩ ⟨i₂, h₂⟩ x₁ x₂ h
      cases h
      rfl
    cases hi : c i
    · let y := Sigma.ι (fun k : {k : Fin m // c k = false} => X k.1) ⟨i, hi⟩ x
      have hy_img : b y = ι₂ i x := by
        dsimp only [y, b]
        rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]
      have hy_smooth : y ∈ (b ≫ πQ₂).smoothLocus := by
        dsimp only [y]
        change x ∈
          Sigma.ι (fun k : {k : Fin m // c k = false} => X k.1) ⟨i, hi⟩ ⁻¹ᵁ
            (b ≫ πQ₂).smoothLocus
        rw [Scheme.Hom.preimage_smoothLocus_eq]
        have hcomp :
            Sigma.ι (fun k : {k : Fin m // c k = false} => X k.1) ⟨i, hi⟩ ≫ b ≫ πQ₂ = π i := by
          rw [hb_π, Sigma.ι_comp_desc]
        have : LocallyOfFinitePresentation (π i) := hπ_lfp i
        rw [Hironaka.Resolution.smoothLocus_congr hcomp]
        exact hx
      have hy_not : y ∉ Set.range (σ false) := by
        rintro ⟨z, hz⟩
        obtain ⟨w, s0, rfl⟩ :=
          TauCeti.AlgebraicGeometry.sigmaι_jointly_surjective (fun _ : W => S) z
        rw [← Scheme.Hom.comp_apply] at hz
        cases hsrc : c (src w)
        · rw [hσ_src false w hsrc, Scheme.Hom.comp_apply] at hz
          have hEq := (AlgebraicGeometry.sigmaι_eq_iff
            (fun k : {k : Fin m // c k = false} => X k.1) ⟨src w, hsrc⟩ ⟨i, hi⟩
            (s w s0) x).mp hz
          obtain ⟨hw, hxw⟩ := hsigma (hlift hEq).symm
          exact h1 w hw s0 (by rw [Scheme.Hom.comp_apply]; exact hxw)
        · have htgt : c (tgt w) = false := by rw [hc w, hsrc]; rfl
          rw [hσ_tgt false w htgt, Scheme.Hom.comp_apply] at hz
          have hEq := (AlgebraicGeometry.sigmaι_eq_iff
            (fun k : {k : Fin m // c k = false} => X k.1) ⟨tgt w, htgt⟩ ⟨i, hi⟩
            (t w s0) x).mp hz
          obtain ⟨hw, hxw⟩ := hsigma (hlift hEq).symm
          exact h2 w hw s0 (by rw [Scheme.Hom.comp_apply]; exact hxw)
      rw [← hy_img]
      exact A7 (S := S) hpo.flip πQ₂ y hy_smooth hy_not
    · let y := Sigma.ι (fun k : {k : Fin m // c k = true} => X k.1) ⟨i, hi⟩ x
      have hy_img : a y = ι₂ i x := by
        dsimp only [y, a]
        rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]
      have hy_smooth : y ∈ (a ≫ πQ₂).smoothLocus := by
        dsimp only [y]
        change x ∈
          Sigma.ι (fun k : {k : Fin m // c k = true} => X k.1) ⟨i, hi⟩ ⁻¹ᵁ
            (a ≫ πQ₂).smoothLocus
        rw [Scheme.Hom.preimage_smoothLocus_eq]
        have hcomp :
            Sigma.ι (fun k : {k : Fin m // c k = true} => X k.1) ⟨i, hi⟩ ≫ a ≫ πQ₂ = π i := by
          rw [ha_π, Sigma.ι_comp_desc]
        have : LocallyOfFinitePresentation (π i) := hπ_lfp i
        rw [Hironaka.Resolution.smoothLocus_congr hcomp]
        exact hx
      have hy_not : y ∉ Set.range (σ true) := by
        rintro ⟨z, hz⟩
        obtain ⟨w, s0, rfl⟩ :=
          TauCeti.AlgebraicGeometry.sigmaι_jointly_surjective (fun _ : W => S) z
        rw [← Scheme.Hom.comp_apply] at hz
        cases hsrc : c (src w)
        · have htgt : c (tgt w) = true := by rw [hc w, hsrc]; rfl
          rw [hσ_tgt true w htgt, Scheme.Hom.comp_apply] at hz
          have hEq := (AlgebraicGeometry.sigmaι_eq_iff
            (fun k : {k : Fin m // c k = true} => X k.1) ⟨tgt w, htgt⟩ ⟨i, hi⟩
            (t w s0) x).mp hz
          obtain ⟨hw, hxw⟩ := hsigma (hlift hEq).symm
          exact h2 w hw s0 (by rw [Scheme.Hom.comp_apply]; exact hxw)
        · rw [hσ_src true w hsrc, Scheme.Hom.comp_apply] at hz
          have hEq := (AlgebraicGeometry.sigmaι_eq_iff
            (fun k : {k : Fin m // c k = true} => X k.1) ⟨src w, hsrc⟩ ⟨i, hi⟩
            (s w s0) x).mp hz
          obtain ⟨hw, hxw⟩ := hsigma (hlift hEq).symm
          exact h1 w hw s0 (by rw [Scheme.Hom.comp_apply]; exact hxw)
      rw [← hy_img]
      exact A7 (S := S) hpo πQ₂ y hy_smooth hy_not
  have k4 : ∀ (i j : Fin m) (x : X i) (y : X j), ι₂ i x = ι₂ j y →
      (∃ h : i = j, y = eqToHom (congrArg X h) x) ∨
      (∃ (w : W) (hw1 : src w = i) (hw2 : tgt w = j) (s0 : S),
        x = (s w ≫ eqToHom (congrArg X hw1)) s0 ∧
        y = (t w ≫ eqToHom (congrArg X hw2)) s0) ∨
      (∃ (w : W) (hw1 : tgt w = i) (hw2 : src w = j) (s0 : S),
        x = (t w ≫ eqToHom (congrArg X hw1)) s0 ∧
        y = (s w ≫ eqToHom (congrArg X hw2)) s0) := by
    intro i j x y hxy
    have hlift : ∀ {b0 : Bool} {k₁ k₂ : {k : Fin m // c k = b0}} {x₁ : X k₁.1} {x₂ : X k₂.1},
        (⟨k₁, x₁⟩ : Σ k : {k : Fin m // c k = b0}, X k.1) = ⟨k₂, x₂⟩ →
        (⟨k₁.1, x₁⟩ : Σ k : Fin m, X k) = ⟨k₂.1, x₂⟩ := by
      rintro b0 ⟨i₁, h₁⟩ ⟨i₂, h₂⟩ x₁ x₂ h
      cases h
      rfl
    cases hi : c i <;> cases hj : c j
    · have hEq :
          b (Sigma.ι (fun k : {k : Fin m // c k = false} => X k.1) ⟨i, hi⟩ x) =
          b (Sigma.ι (fun k : {k : Fin m // c k = false} => X k.1) ⟨j, hj⟩ y) := by
        dsimp only [b]
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Sigma.ι_comp_desc,
          Sigma.ι_comp_desc]
        exact hxy
      have hInj := Scheme.Hom.injective b hEq
      have hSig := (AlgebraicGeometry.sigmaι_eq_iff
        (fun k : {k : Fin m // c k = false} => X k.1) ⟨i, hi⟩ ⟨j, hj⟩ x y).mp hInj
      exact Or.inl (hsigma (hlift hSig).symm)
    · have hEq :
          a (Sigma.ι (fun k : {k : Fin m // c k = true} => X k.1) ⟨j, hj⟩ y) =
          b (Sigma.ι (fun k : {k : Fin m // c k = false} => X k.1) ⟨i, hi⟩ x) := by
        dsimp only [a, b]
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Sigma.ι_comp_desc,
          Sigma.ι_comp_desc]
        exact hxy.symm
      obtain ⟨z0, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := a) (g := b)
        (Sigma.ι (fun k : {k : Fin m // c k = true} => X k.1) ⟨j, hj⟩ y)
        (Sigma.ι (fun k : {k : Fin m // c k = false} => X k.1) ⟨i, hi⟩ x) hEq
      obtain ⟨w, s0, hw0⟩ := TauCeti.AlgebraicGeometry.sigmaι_jointly_surjective (fun _ : W => S)
        (hpb.isoPullback.inv z0)
      have hz_true : (Sigma.ι (fun _ : W => S) w ≫ σ true) s0 =
          Sigma.ι (fun k : {k : Fin m // c k = true} => X k.1) ⟨j, hj⟩ y := by
        rw [Scheme.Hom.comp_apply, hw0, ← Scheme.Hom.comp_apply, hpb.isoPullback_inv_fst, hz1]
      have hz_false : (Sigma.ι (fun _ : W => S) w ≫ σ false) s0 =
          Sigma.ι (fun k : {k : Fin m // c k = false} => X k.1) ⟨i, hi⟩ x := by
        rw [Scheme.Hom.comp_apply, hw0, ← Scheme.Hom.comp_apply, hpb.isoPullback_inv_snd, hz2]
      cases hsrc : c (src w)
      · have htgt : c (tgt w) = true := by rw [hc w, hsrc]; rfl
        rw [hσ_tgt true w htgt, Scheme.Hom.comp_apply] at hz_true
        rw [hσ_src false w hsrc, Scheme.Hom.comp_apply] at hz_false
        have hEq1 := (AlgebraicGeometry.sigmaι_eq_iff
          (fun k : {k : Fin m // c k = false} => X k.1) ⟨src w, hsrc⟩ ⟨i, hi⟩
          (s w s0) x).mp hz_false
        have hEq2 := (AlgebraicGeometry.sigmaι_eq_iff
          (fun k : {k : Fin m // c k = true} => X k.1) ⟨tgt w, htgt⟩ ⟨j, hj⟩
          (t w s0) y).mp hz_true
        obtain ⟨hw1, hxw⟩ := hsigma (hlift hEq1).symm
        obtain ⟨hw2, hyw⟩ := hsigma (hlift hEq2).symm
        exact Or.inr (Or.inl ⟨w, hw1, hw2, s0,
          by rw [Scheme.Hom.comp_apply]; exact hxw,
          by rw [Scheme.Hom.comp_apply]; exact hyw⟩)
      · have htgt : c (tgt w) = false := by rw [hc w, hsrc]; rfl
        rw [hσ_src true w hsrc, Scheme.Hom.comp_apply] at hz_true
        rw [hσ_tgt false w htgt, Scheme.Hom.comp_apply] at hz_false
        have hEq1 := (AlgebraicGeometry.sigmaι_eq_iff
          (fun k : {k : Fin m // c k = false} => X k.1) ⟨tgt w, htgt⟩ ⟨i, hi⟩
          (t w s0) x).mp hz_false
        have hEq2 := (AlgebraicGeometry.sigmaι_eq_iff
          (fun k : {k : Fin m // c k = true} => X k.1) ⟨src w, hsrc⟩ ⟨j, hj⟩
          (s w s0) y).mp hz_true
        obtain ⟨hw1, hxw⟩ := hsigma (hlift hEq1).symm
        obtain ⟨hw2, hyw⟩ := hsigma (hlift hEq2).symm
        exact Or.inr (Or.inr ⟨w, hw1, hw2, s0,
          by rw [Scheme.Hom.comp_apply]; exact hxw,
          by rw [Scheme.Hom.comp_apply]; exact hyw⟩)
    · have hEq :
          a (Sigma.ι (fun k : {k : Fin m // c k = true} => X k.1) ⟨i, hi⟩ x) =
          b (Sigma.ι (fun k : {k : Fin m // c k = false} => X k.1) ⟨j, hj⟩ y) := by
        dsimp only [a, b]
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Sigma.ι_comp_desc,
          Sigma.ι_comp_desc]
        exact hxy
      obtain ⟨z0, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := a) (g := b)
        (Sigma.ι (fun k : {k : Fin m // c k = true} => X k.1) ⟨i, hi⟩ x)
        (Sigma.ι (fun k : {k : Fin m // c k = false} => X k.1) ⟨j, hj⟩ y) hEq
      obtain ⟨w, s0, hw0⟩ := TauCeti.AlgebraicGeometry.sigmaι_jointly_surjective (fun _ : W => S)
        (hpb.isoPullback.inv z0)
      have hz_true : (Sigma.ι (fun _ : W => S) w ≫ σ true) s0 =
          Sigma.ι (fun k : {k : Fin m // c k = true} => X k.1) ⟨i, hi⟩ x := by
        rw [Scheme.Hom.comp_apply, hw0, ← Scheme.Hom.comp_apply, hpb.isoPullback_inv_fst, hz1]
      have hz_false : (Sigma.ι (fun _ : W => S) w ≫ σ false) s0 =
          Sigma.ι (fun k : {k : Fin m // c k = false} => X k.1) ⟨j, hj⟩ y := by
        rw [Scheme.Hom.comp_apply, hw0, ← Scheme.Hom.comp_apply, hpb.isoPullback_inv_snd, hz2]
      cases hsrc : c (src w)
      · have htgt : c (tgt w) = true := by rw [hc w, hsrc]; rfl
        rw [hσ_tgt true w htgt, Scheme.Hom.comp_apply] at hz_true
        rw [hσ_src false w hsrc, Scheme.Hom.comp_apply] at hz_false
        have hEq1 := (AlgebraicGeometry.sigmaι_eq_iff
          (fun k : {k : Fin m // c k = true} => X k.1) ⟨tgt w, htgt⟩ ⟨i, hi⟩
          (t w s0) x).mp hz_true
        have hEq2 := (AlgebraicGeometry.sigmaι_eq_iff
          (fun k : {k : Fin m // c k = false} => X k.1) ⟨src w, hsrc⟩ ⟨j, hj⟩
          (s w s0) y).mp hz_false
        obtain ⟨hw1, hxw⟩ := hsigma (hlift hEq1).symm
        obtain ⟨hw2, hyw⟩ := hsigma (hlift hEq2).symm
        exact Or.inr (Or.inr ⟨w, hw1, hw2, s0,
          by rw [Scheme.Hom.comp_apply]; exact hxw,
          by rw [Scheme.Hom.comp_apply]; exact hyw⟩)
      · have htgt : c (tgt w) = false := by rw [hc w, hsrc]; rfl
        rw [hσ_src true w hsrc, Scheme.Hom.comp_apply] at hz_true
        rw [hσ_tgt false w htgt, Scheme.Hom.comp_apply] at hz_false
        have hEq1 := (AlgebraicGeometry.sigmaι_eq_iff
          (fun k : {k : Fin m // c k = true} => X k.1) ⟨src w, hsrc⟩ ⟨i, hi⟩
          (s w s0) x).mp hz_true
        have hEq2 := (AlgebraicGeometry.sigmaι_eq_iff
          (fun k : {k : Fin m // c k = false} => X k.1) ⟨tgt w, htgt⟩ ⟨j, hj⟩
          (t w s0) y).mp hz_false
        obtain ⟨hw1, hxw⟩ := hsigma (hlift hEq1).symm
        obtain ⟨hw2, hyw⟩ := hsigma (hlift hEq2).symm
        exact Or.inr (Or.inl ⟨w, hw1, hw2, s0,
          by rw [Scheme.Hom.comp_apply]; exact hxw,
          by rw [Scheme.Hom.comp_apply]; exact hyw⟩)
    · have hEq :
          a (Sigma.ι (fun k : {k : Fin m // c k = true} => X k.1) ⟨i, hi⟩ x) =
          a (Sigma.ι (fun k : {k : Fin m // c k = true} => X k.1) ⟨j, hj⟩ y) := by
        dsimp only [a]
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Sigma.ι_comp_desc,
          Sigma.ι_comp_desc]
        exact hxy
      have hInj := Scheme.Hom.injective a hEq
      have hSig := (AlgebraicGeometry.sigmaι_eq_iff
        (fun k : {k : Fin m // c k = true} => X k.1) ⟨i, hi⟩ ⟨j, hj⟩ x y).mp hInj
      exact Or.inl (hsigma (hlift hSig).symm)
  have hpt : ∀ (i : Fin m) (x : X i), ι₂ i x = φ (ι i x) := by
    intro i x
    rw [← hφ i]
    rfl
  refine ⟨hprest.mpr k1, hgenIso.mpr k2, ?_, ?_⟩
  · intro _ i x hx h1 h2
    have hQ : LocallyOfFinitePresentation (φ ≫ πQ₂) := by
      have h := ‹LocallyOfFinitePresentation πQ›
      rwa [hπQ] at h
    have h₂ : LocallyOfFinitePresentation πQ₂ :=
      (CategoryTheory.MorphismProperty.cancel_left_of_respectsIso
        (@AlgebraicGeometry.LocallyOfFinitePresentation) φ πQ₂).mp hQ
    haveI : LocallyOfFinitePresentation πQ₂ := h₂
    have hs : ι i x ∈ πQ.smoothLocus ↔ φ (ι i x) ∈ πQ₂.smoothLocus := by
      have hpre : πQ.smoothLocus = (φ ⁻¹ᵁ πQ₂.smoothLocus : Q.Opens) :=
        Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_iso
          ⟨φ, ψ, hφψ, hψφ⟩ (Iso.refl S) πQ πQ₂
          (by rw [Iso.refl_hom, Category.comp_id]; exact hπQ.symm)
      rw [hpre]
      exact Iff.rfl
    exact hs.mpr (by rw [← hpt]; exact k3 i x hx h1 h2)
  · intro i j x y hxy
    exact k4 i j x y (by rw [hpt i x, hpt j y, hxy])

end HodgeAtoms.Stack
