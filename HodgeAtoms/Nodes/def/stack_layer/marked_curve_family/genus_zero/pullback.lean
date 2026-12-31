module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family.genus_zero
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_pullback
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.OpenImmersion

/-!
# Genus zero of marked curve families is stable under base change
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms

namespace Stack

universe u

/-- If an `n`-marked prestable curve family `F` over `T` has genus zero, so does its base change
`F.pullback h` along any morphism of schemes `h : T' ⟶ T`. -/
@[blueprint "def.stack_layer.marked_curve_family.genus_zero.pullback"]
theorem MarkedCurveFamily.GenusZero.pullback {T T' : Scheme.{u}} {n : ℕ} (h : T' ⟶ T)
    {F : MarkedCurveFamily T n} (hF : F.GenusZero) : (F.pullback h).GenusZero := by
  intro V f hf P e hcomp hmark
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
  set t : Spec (.of K) ⟶ T := s ≫ f ≫ h with ht
  obtain ⟨𝒰, h𝒰⟩ := F.etaleLocally
  have hstab : Scheme.etalePrecoverage.IsStableUnderBaseChange :=
    @Scheme.instIsStableUnderBaseChangePrecoverageOfIsJointlySurjectivePreservingOfIsStableUnderBaseChange
      @Etale.{u} (Scheme.isJointlySurjectivePreserving _) inferInstance
  -- The pullback of the etale cover along `t`: a jointly surjective etale family over `Spec K`.
  haveI : Scheme.JointlySurjective Scheme.etalePrecoverage :=
    Scheme.instJointlySurjectivePrecoverage (P := @Etale)
  obtain ⟨i, y, -⟩ := Scheme.Cover.exists_eq (𝒰.pullback₁ t) (IsLocalRing.closedPoint K)
  let iU : 𝒰.I₀ := i
  haveI : Etale (𝒰.f iU) := 𝒰.map_prop iU
  have hEt : Etale (Limits.pullback.fst t (𝒰.f iU)) := MorphismProperty.pullback_fst _ _ inferInstance
  haveI := hEt
  have hJac : JacobsonSpace ((Limits.pullback t (𝒰.f iU) : Scheme.{u})) :=
    LocallyOfFiniteType.jacobsonSpace (Limits.pullback.fst t (𝒰.f iU))
  obtain ⟨w, -, hw⟩ :=
    nonempty_inter_closedPoints (X := (Limits.pullback t (𝒰.f iU) : Scheme.{u})) (Z := Set.univ)
      ⟨y, trivial⟩ isClosed_univ.isLocallyClosed
  set k : Spec (.of K) ⟶ Limits.pullback t (𝒰.f iU) :=
    pointOfClosedPoint (Limits.pullback.fst t (𝒰.f iU)) w hw with hk_def
  have hk : k ≫ Limits.pullback.fst t (𝒰.f iU) = 𝟙 _ :=
    pointOfClosedPoint_comp (Limits.pullback.fst t (𝒰.f iU)) w hw
  -- The lift of `t` to `𝒰.X iU`.
  set si : Spec (.of K) ⟶ 𝒰.X iU := k ≫ Limits.pullback.snd t (𝒰.f iU) with hsi_def
  have hsi : si ≫ 𝒰.f iU = t := by
    rw [hsi_def, Category.assoc, ← Limits.pullback.condition, ← Category.assoc, hk, Category.id_comp]
  obtain ⟨P0, e0, he0, hm0⟩ := h𝒰 iU
  have hP0 : Stack.GenusZero P0.toBase := hF (𝒰.X iU) (𝒰.f iU) (𝒰.map_prop iU) P0 e0 he0 hm0
  have hfib0 : Subsingleton (Cohomology
      (SheafOfModules.unit (Limits.pullback P0.toBase si).ringCatSheaf) 1) := hP0 K si
  -- The two geometric fibres are isomorphic: both are the pullback of `F.space` along `t`.
  have hM : (F.pullback h).space.hom.hom =
      Limits.pullback.snd F.space.hom.hom (yoneda.map h) := rfl
  have hcomp' := hcomp
  have he0' := he0
  have eq1 : (yoneda.map P.toBase) ≫ 𝟙 _ =
      e.inv ≫ Limits.pullback.snd (F.pullback h).space.hom.hom (yoneda.map f) := by
    rw [Category.comp_id, ← hcomp', ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have eq2 : (yoneda.map s) ≫ 𝟙 _ = (𝟙 _) ≫ (yoneda.map s) := by simp
  have isoL : Limits.pullback (yoneda.map P.toBase) (yoneda.map s) ≅
      Limits.pullback (Limits.pullback.snd (F.pullback h).space.hom.hom (yoneda.map f)) (yoneda.map s) :=
    asIso (Limits.pullback.map _ _ _ _ e.inv (𝟙 _) (𝟙 _) eq1 eq2)
  have eq1' : (yoneda.map P0.toBase) ≫ 𝟙 _ =
      e0.inv ≫ Limits.pullback.snd F.space.hom.hom (yoneda.map (𝒰.f iU)) := by
    rw [Category.comp_id, ← he0', ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have eq2' : (yoneda.map si) ≫ 𝟙 _ = (𝟙 _) ≫ (yoneda.map si) := by simp
  have isoR : Limits.pullback (yoneda.map P0.toBase) (yoneda.map si) ≅
      Limits.pullback (Limits.pullback.snd F.space.hom.hom (yoneda.map (𝒰.f iU))) (yoneda.map si) :=
    asIso (Limits.pullback.map _ _ _ _ e0.inv (𝟙 _) (𝟙 _) eq1' eq2')
  have isoMidL : Limits.pullback (Limits.pullback.snd (F.pullback h).space.hom.hom (yoneda.map f))
        (yoneda.map s) ≅
      Limits.pullback F.space.hom.hom (yoneda.map (s ≫ f ≫ h)) := by
    have h1 : Limits.pullback (Limits.pullback.snd (F.pullback h).space.hom.hom (yoneda.map f))
        (yoneda.map s) ≅
        Limits.pullback (F.pullback h).space.hom.hom ((yoneda.map s) ≫ (yoneda.map f)) :=
      Limits.pullbackLeftPullbackSndIso _ _ _
    have h2 : Limits.pullback (F.pullback h).space.hom.hom ((yoneda.map s) ≫ (yoneda.map f)) ≅
        Limits.pullback F.space.hom.hom (((yoneda.map s) ≫ (yoneda.map f)) ≫ (yoneda.map h)) := by
      rw [hM]
      exact Limits.pullbackLeftPullbackSndIso _ _ _
    have h3 : ((yoneda.map s) ≫ (yoneda.map f)) ≫ (yoneda.map h) =
        yoneda.map (s ≫ f ≫ h) := by
      rw [← yoneda.map_comp, ← yoneda.map_comp, Category.assoc]
    erw [h3] at h2
    exact h1 ≪≫ h2
  have isoMidR : Limits.pullback (Limits.pullback.snd F.space.hom.hom (yoneda.map (𝒰.f iU)))
        (yoneda.map si) ≅
      Limits.pullback F.space.hom.hom (yoneda.map (s ≫ f ≫ h)) := by
    have h1 := Limits.pullbackLeftPullbackSndIso F.space.hom.hom (yoneda.map (𝒰.f iU)) (yoneda.map si)
    have h2 : (yoneda.map si) ≫ (yoneda.map (𝒰.f iU)) = yoneda.map (s ≫ f ≫ h) := by
      rw [← yoneda.map_comp, hsi]
    exact h1 ≪≫ eqToIso (congrArg (fun g => Limits.pullback F.space.hom.hom g) h2)
  have isoPresh : Limits.pullback (yoneda.map P.toBase) (yoneda.map s) ≅
      Limits.pullback (yoneda.map P0.toBase) (yoneda.map si) :=
    isoL ≪≫ isoMidL ≪≫ isoMidR.symm ≪≫ isoR.symm
  have isoPresh' : yoneda.obj (Limits.pullback P.toBase s) ≅ yoneda.obj (Limits.pullback P0.toBase si) :=
    PreservesPullback.iso yoneda P.toBase s ≪≫ isoPresh ≪≫
      (PreservesPullback.iso yoneda P0.toBase si).symm
  exact key (yoneda.preimageIso isoPresh') hfib0

end Stack

end HodgeAtoms
