module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family.genus_zero
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.Cohomology.OpenImmersion
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.Stack

universe u v

/-- An fppf sheaf over `T` which is fppf-locally (along `U i ⟶ T`) the total space of genus-zero
marked prestable curve families, by pullback squares, has genus zero in the presheaf form of
`MarkedCurveFamily.GenusZero` (structure map `π`, markings `s`): every pointed prestable family
over an étale `V ⟶ T` whose total space is the pullback of `X` has genus zero. Genus is
fibrewise, and a geometric fibre over `T` lifts to some `U i` and then to an étale-local model
of `F i` over `U i`. -/
@[blueprint "marked_curve_family_fppf_recognition.genus_zero"]
theorem markedCurveFamily_fppfRecognition_genusZero {n : ℕ} {T : Scheme.{u}} {ι : Type v}
    {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ T)
    (hcover : Sieve.ofArrows U f ∈ Scheme.fppfTopology T)
    (X : SchemePresheaf.{u}) (π : X ⟶ yoneda.obj T) (s : Fin n → (yoneda.obj T ⟶ X))
    (F : ∀ i, MarkedCurveFamily (U i) n)
    (hgenus : ∀ i, (F i).GenusZero)
    (a : ∀ i, (F i).space.left.obj ⟶ X)
    (ha : ∀ i, IsPullback (a i) (F i).space.hom.hom π (yoneda.map (f i))) :
    ∀ (V : Scheme.{u}) (g : V ⟶ T), Etale g →
      ∀ (P : PointedPrestableFamily V n)
        (e : pullback π (yoneda.map g) ≅ yoneda.obj P.total),
        e.hom ≫ yoneda.map P.toBase = pullback.snd π (yoneda.map g) →
        (∀ j, yoneda.map (P.marking j) ≫ e.inv ≫ pullback.fst π (yoneda.map g) =
          yoneda.map g ≫ s j) →
        GenusZero P.toBase := by
  intro V g hg P e he hm
  -- `H¹(𝒪)` is invariant under isomorphisms of schemes (as in the scheme-level pullback lemma).
  have key : ∀ {Y Y' : Scheme.{u}} (e' : Y ≅ Y'),
      Subsingleton (Cohomology (SheafOfModules.unit Y'.ringCatSheaf) 1) →
        Subsingleton (Cohomology (SheafOfModules.unit Y.ringCatSheaf) 1) := by
    intro Y Y' e' hY'
    have htop : e'.hom.opensRange = ⊤ := Scheme.Hom.opensRange_of_isIso e'.hom
    have h1 : Subsingleton (cohomologyOn (SheafOfModules.unit Y'.ringCatSheaf) 1
        e'.hom.opensRange) := by
      rw [htop]
      let i := cohomologyOnTopIso (SheafOfModules.unit Y'.ringCatSheaf) 1
      exact i.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr hY'
    let i2 := Scheme.Modules.cohomologyOnOpensRangeIso e'.hom
      (SheafOfModules.unit Y'.ringCatSheaf) 1
    have h2 : Subsingleton (Cohomology
        (Scheme.Modules.restrict (SheafOfModules.unit Y'.ringCatSheaf) e'.hom) 1) :=
      i2.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp h1
    let i3 := (cohomologyFunctor Y 1).mapIso (Scheme.Modules.restrictUnitIso e'.hom)
    exact i3.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp h2
  intro K _ _ s
  -- The geometric point of `T` determined by `s`.
  set t : Spec (.of K) ⟶ T := s ≫ g with ht
  -- Lift `t` through the fppf covering sieve to some `U i`.
  have hmem := hcover
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hmem
  obtain ⟨R, ⟨hsurj, hfppf⟩, hRS⟩ := hmem
  obtain ⟨Y, g0, hg0R, y0, hy0⟩ : ∃ (Y : Scheme.{u}) (g0 : Y ⟶ T), R g0 ∧
      ∃ y : Y, g0 y = t (IsLocalRing.closedPoint K) := by
    obtain ⟨Y, g0, hg0, hpt⟩ := hsurj (t (IsLocalRing.closedPoint K))
    cases hg0 with
    | @of Y g0 hg0R =>
      obtain ⟨y0, hy0⟩ := hpt
      exact ⟨Y, g0, hg0R, y0, hy0⟩
  have hg0S : (Sieve.ofArrows U f).arrows g0 := hRS Y g0 hg0R
  obtain ⟨i, h, hh⟩ := (Sieve.mem_ofArrows_iff U f g0).mp hg0S
  haveI : LocallyOfFinitePresentation g0 := (hfppf hg0R).2
  haveI : JacobsonSpace (Limits.pullback t g0 : Scheme.{u}) :=
    LocallyOfFiniteType.jacobsonSpace (Limits.pullback.fst t g0)
  obtain ⟨z0, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := t) (g := g0)
    (IsLocalRing.closedPoint K) y0 hy0.symm
  obtain ⟨w, -, hw⟩ :=
    nonempty_inter_closedPoints (X := (Limits.pullback t g0 : Scheme.{u})) (Z := Set.univ)
      ⟨z0, trivial⟩ isClosed_univ.isLocallyClosed
  set k : Spec (.of K) ⟶ Limits.pullback t g0 :=
    pointOfClosedPoint (Limits.pullback.fst t g0) w hw with hk_def
  have hk : k ≫ Limits.pullback.fst t g0 = 𝟙 _ :=
    pointOfClosedPoint_comp (Limits.pullback.fst t g0) w hw
  set lY : Spec (.of K) ⟶ Y := k ≫ Limits.pullback.snd t g0 with hlY_def
  have hlY : lY ≫ g0 = t := by
    rw [hlY_def, Category.assoc, ← Limits.pullback.condition, ← Category.assoc, hk,
      Category.id_comp]
  set l : Spec (.of K) ⟶ U i := lY ≫ h with hl_def
  have hl : l ≫ f i = t := by
    rw [hl_def, Category.assoc, ← hh]; exact hlY
  -- Lift `l` through the etale cover used by `F i`.
  obtain ⟨𝒰, h𝒰⟩ := (F i).etaleLocally
  haveI hstab : Scheme.etalePrecoverage.IsStableUnderBaseChange :=
    @Scheme.instIsStableUnderBaseChangePrecoverageOfIsJointlySurjectivePreservingOfIsStableUnderBaseChange
      @Etale.{u} (Scheme.isJointlySurjectivePreserving _) inferInstance
  haveI : Scheme.JointlySurjective Scheme.etalePrecoverage :=
    Scheme.instJointlySurjectivePrecoverage (P := @Etale)
  obtain ⟨iU, y, -⟩ := Scheme.Cover.exists_eq (𝒰.pullback₁ l) (IsLocalRing.closedPoint K)
  let iU' : 𝒰.I₀ := iU
  haveI : Etale (𝒰.f iU') := 𝒰.map_prop iU'
  have hEt : Etale (Limits.pullback.fst l (𝒰.f iU')) := MorphismProperty.pullback_fst _ _ inferInstance
  haveI := hEt
  have hJac : JacobsonSpace ((Limits.pullback l (𝒰.f iU') : Scheme.{u})) :=
    LocallyOfFiniteType.jacobsonSpace (Limits.pullback.fst l (𝒰.f iU'))
  obtain ⟨w, -, hw⟩ :=
    nonempty_inter_closedPoints (X := (Limits.pullback l (𝒰.f iU') : Scheme.{u})) (Z := Set.univ)
      ⟨y, trivial⟩ isClosed_univ.isLocallyClosed
  set k : Spec (.of K) ⟶ Limits.pullback l (𝒰.f iU') :=
    pointOfClosedPoint (Limits.pullback.fst l (𝒰.f iU')) w hw with hk_def
  have hk : k ≫ Limits.pullback.fst l (𝒰.f iU') = 𝟙 _ :=
    pointOfClosedPoint_comp (Limits.pullback.fst l (𝒰.f iU')) w hw
  set si : Spec (.of K) ⟶ 𝒰.X iU' := k ≫ Limits.pullback.snd l (𝒰.f iU') with hsi_def
  have hsi : si ≫ 𝒰.f iU' = l := by
    rw [hsi_def, Category.assoc, ← Limits.pullback.condition, ← Category.assoc, hk, Category.id_comp]
  obtain ⟨P0, e0, he0, hm0⟩ := h𝒰 iU'
  have hP0 : GenusZero P0.toBase :=
    hgenus i (𝒰.X iU') (𝒰.f iU') (𝒰.map_prop iU') P0 e0 he0 hm0
  have hfib0 : Subsingleton (Cohomology
      (SheafOfModules.unit (Limits.pullback P0.toBase si).ringCatSheaf) 1) := hP0 K si
  -- The two geometric fibres are isomorphic: both are the pullback of `X` along `t`.
  have eq1 : (yoneda.map P.toBase) ≫ 𝟙 _ =
      e.inv ≫ Limits.pullback.snd π (yoneda.map g) := by
    rw [Category.comp_id, ← he, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have eq2 : (yoneda.map s) ≫ 𝟙 _ = (𝟙 _) ≫ (yoneda.map s) := by simp
  have isoL : Limits.pullback (yoneda.map P.toBase) (yoneda.map s) ≅
      Limits.pullback (Limits.pullback.snd π (yoneda.map g)) (yoneda.map s) :=
    asIso (Limits.pullback.map _ _ _ _ e.inv (𝟙 _) (𝟙 _) eq1 eq2)
  have eq1' : (yoneda.map P0.toBase) ≫ 𝟙 _ =
      e0.inv ≫ Limits.pullback.snd (F i).space.hom.hom (yoneda.map (𝒰.f iU')) := by
    rw [Category.comp_id, ← he0, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have eq2' : (yoneda.map si) ≫ 𝟙 _ = (𝟙 _) ≫ (yoneda.map si) := by simp
  have isoR : Limits.pullback (yoneda.map P0.toBase) (yoneda.map si) ≅
      Limits.pullback (Limits.pullback.snd (F i).space.hom.hom (yoneda.map (𝒰.f iU')))
        (yoneda.map si) :=
    asIso (Limits.pullback.map _ _ _ _ e0.inv (𝟙 _) (𝟙 _) eq1' eq2')
  have isoMidL : Limits.pullback (Limits.pullback.snd π (yoneda.map g)) (yoneda.map s) ≅
      Limits.pullback (F i).space.hom.hom (yoneda.map l) := by
    have htg : (yoneda.map s) ≫ (yoneda.map g) = yoneda.map t := by
      rw [← yoneda.map_comp, ← ht]
    have isoLeft : Limits.pullback (Limits.pullback.snd π (yoneda.map g)) (yoneda.map s) ≅
        Limits.pullback π (yoneda.map t) :=
      Limits.pullbackLeftPullbackSndIso π (yoneda.map g) (yoneda.map s) ≪≫
        eqToIso (congrArg (fun gg => Limits.pullback π gg) htg)
    have h1 := Limits.pullbackLeftPullbackSndIso π (yoneda.map (f i)) (yoneda.map l)
    have h2 : (yoneda.map l) ≫ (yoneda.map (f i)) = yoneda.map t := by
      rw [← yoneda.map_comp, hl]
    have isoA : Limits.pullback (Limits.pullback.snd π (yoneda.map (f i))) (yoneda.map l) ≅
        Limits.pullback π (yoneda.map t) :=
      h1 ≪≫ eqToIso (congrArg (fun gg => Limits.pullback π gg) h2)
    have hsnd : (ha i).isoPullback.hom ≫
        Limits.pullback.snd π (yoneda.map (f i)) = (F i).space.hom.hom :=
      (ha i).isoPullback_hom_snd
    have eq1B : Limits.pullback.snd π (yoneda.map (f i)) ≫ 𝟙 _ =
        (ha i).isoPullback.inv ≫ (F i).space.hom.hom := by
      rw [Category.comp_id]
      have h1 : (ha i).isoPullback.inv ≫ (F i).space.hom.hom =
          (ha i).isoPullback.inv ≫ ((ha i).isoPullback.hom ≫
            Limits.pullback.snd π (yoneda.map (f i))) :=
        congrArg ((ha i).isoPullback.inv ≫ ·) hsnd.symm
      rw [h1]
      exact (Iso.inv_hom_id_assoc (ha i).isoPullback
        (Limits.pullback.snd π (yoneda.map (f i)))).symm
    have hC : IsPullback (ha i).isoPullback.inv (Limits.pullback.snd π (yoneda.map (f i)))
        (F i).space.hom.hom (𝟙 _) :=
      @IsPullback.of_horiz_isIso _ _ _ _ _ _ _ _ _ _
        ⟨(ha i).isoPullback.hom, (ha i).isoPullback.inv_hom_id, (ha i).isoPullback.hom_inv_id⟩
        ⟨𝟙 _, Category.comp_id _, Category.comp_id _⟩ ⟨eq1B.symm⟩
    have hA : IsPullback
        (Limits.pullback.fst (Limits.pullback.snd π (yoneda.map (f i))) (yoneda.map l))
        (Limits.pullback.snd (Limits.pullback.snd π (yoneda.map (f i))) (yoneda.map l))
        (Limits.pullback.snd π (yoneda.map (f i))) (yoneda.map l) :=
      IsPullback.of_hasPullback _ _
    have isoB : Limits.pullback (Limits.pullback.snd π (yoneda.map (f i))) (yoneda.map l) ≅
        Limits.pullback (F i).space.hom.hom (yoneda.map l) :=
      (hA.paste_horiz hC).isoPullback ≪≫
        eqToIso (congrArg (fun gg => Limits.pullback (F i).space.hom.hom gg)
          (Category.comp_id _))
    exact isoLeft ≪≫ isoA.symm ≪≫ isoB
  have isoMidR : Limits.pullback (Limits.pullback.snd (F i).space.hom.hom (yoneda.map (𝒰.f iU')))
        (yoneda.map si) ≅
      Limits.pullback (F i).space.hom.hom (yoneda.map l) := by
    have h1 := Limits.pullbackLeftPullbackSndIso (F i).space.hom.hom (yoneda.map (𝒰.f iU'))
      (yoneda.map si)
    have h2 : (yoneda.map si) ≫ (yoneda.map (𝒰.f iU')) = yoneda.map l := by
      rw [← yoneda.map_comp, hsi]
    exact h1 ≪≫ eqToIso (congrArg (fun gg => Limits.pullback (F i).space.hom.hom gg) h2)
  have isoPresh : Limits.pullback (yoneda.map P.toBase) (yoneda.map s) ≅
      Limits.pullback (yoneda.map P0.toBase) (yoneda.map si) :=
    isoL ≪≫ isoMidL ≪≫ isoMidR.symm ≪≫ isoR.symm
  have isoPresh' : yoneda.obj (Limits.pullback P.toBase s) ≅ yoneda.obj (Limits.pullback P0.toBase si) :=
    PreservesPullback.iso yoneda P.toBase s ≪≫ isoPresh ≪≫
      (PreservesPullback.iso yoneda P0.toBase si).symm
  exact key (yoneda.preimageIso isoPresh') hfib0

end HodgeAtoms.Stack
