module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.rational_chow_zero_section_gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.rational_chow_zero_section_gysin.api
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_iso_invariance

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Zero-section Gysin images of rational Chow classes on two vector bundles over `X` agree when
the classes pull back to the same class on a common vector-bundle refinement `W` over `X` along
flat morphisms commuting with the projections to `X`.

This is a formal consequence of the stack-level providers named in the `.node`: the Gysin maps are
inverses of the bundle pullbacks, the given 2-cells identify the composite pullbacks with the
pullback along `W`, functoriality expands each composite, and homotopy injectivity of the `W`
pullback finishes. -/
@[blueprint "cone_presentation_independence_over_field"]
theorem conePresentationIndependenceOverField
    {k : Type u} [Field k]
    (X : StackOver (Spec (CommRingCat.of k)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (rG rH rW : ℕ)
    (EG : StackFiniteLocallyFreeModule X.X)
    (bundleG : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 rG EG)
    (EH : StackFiniteLocallyFreeModule X.X)
    (bundleH : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 rH EH)
    (EW : StackFiniteLocallyFreeModule X.X)
    (bundleW : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 rW EW) :
    let VG : StackOver (Spec (CommRingCat.of k)) :=
      ⟨bundleG.total, bundleG.proj.vcomp X.toBase⟩
    let πG : StackOver.Hom VG X := Over.homMk bundleG.proj rfl
    let VH : StackOver (Spec (CommRingCat.of k)) :=
      ⟨bundleH.total, bundleH.proj.vcomp X.toBase⟩
    let πH : StackOver.Hom VH X := Over.homMk bundleH.proj rfl
    let VW : StackOver (Spec (CommRingCat.of k)) :=
      ⟨bundleW.total, bundleW.proj.vcomp X.toBase⟩
    let πW : StackOver.Hom VW X := Over.homMk bundleW.proj rfl
    ∀ (hVG : IsDeligneMumford VG.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack VG ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack VG)
      (hVH : IsDeligneMumford VH.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack VH ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack VH)
      (hVW : IsDeligneMumford VW.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack VW ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack VW)
      (hfG : IsFlatMorphismDMStacks πG.left) (hfH : IsFlatMorphismDMStacks πH.left)
      (hfW : IsFlatMorphismDMStacks πW.left)
      (hrG : IsPureRelativeDimensionDMStacks πG.left rG)
      (hrH : IsPureRelativeDimensionDMStacks πH.left rH)
      (hrW : IsPureRelativeDimensionDMStacks πW.left rW)
      (p : StackOver.Hom VW VG) (q : StackOver.Hom VW VH)
      (hpX : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := VW.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
        (p.left.vcomp bundleG.proj) bundleW.proj)
      (hqX : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := VW.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
        (q.left.vcomp bundleH.proj) bundleW.proj)
      (n m : ℕ)
      (hp : IsFlatMorphismDMStacks p.left) (hq : IsFlatMorphismDMStacks q.left)
      (hpn : IsPureRelativeDimensionDMStacks p.left n)
      (hqm : IsPureRelativeDimensionDMStacks q.left m)
      (hrWG : rW = rG + n) (hrWH : rW = rH + m)
      (e dG dH : ℤ)
      (heG : dG = e + (rG : ℤ)) (heH : dH = e + (rH : ℤ))
      (cG : rationalChowGroup VG.X dG) (cH : rationalChowGroup VH.X dH)
      (hCycle : rationalChowFlatPullback hVW hVG p hp n hpn dG cG =
        (by omega : dG + (n : ℤ) = dH + (m : ℤ)).symm ▸
          rationalChowFlatPullback hVW hVH q hq m hqm dH cH),
      rationalChowZeroSectionGysin X hX rG EG bundleG hVG hfG hrG e (heG ▸ cG) =
        rationalChowZeroSectionGysin X hX rH EH bundleH hVH hfH hrH e (heH ▸ cH) := by
  dsimp only
  intro hVG hVH hVW hfG hfH hfW hrG hrH hrW p q hpX hqX n m hp hq hpn hqm hrWG hrWH e dG dH
    heG heH cG cH hCycle
  -- the six bundles and projections of the statement
  let VG : StackOver (Spec (CommRingCat.of k)) := ⟨bundleG.total, bundleG.proj.vcomp X.toBase⟩
  let πG : StackOver.Hom VG X := Over.homMk bundleG.proj rfl
  let VH : StackOver (Spec (CommRingCat.of k)) := ⟨bundleH.total, bundleH.proj.vcomp X.toBase⟩
  let πH : StackOver.Hom VH X := Over.homMk bundleH.proj rfl
  let VW : StackOver (Spec (CommRingCat.of k)) := ⟨bundleW.total, bundleW.proj.vcomp X.toBase⟩
  let πW : StackOver.Hom VW X := Over.homMk bundleW.proj rfl
  -- A degree cast is heterogeneously equal to the class it casts.
  have hreindex : ∀ {Y : StackInGroupoids.{u}} {a b : ℤ} (h : a = b)
      (x : rationalChowGroup Y a), HEq (rationalChowReindex (X := Y) h x) x := by
    intro Y a b h x
    cases h
    exact HEq.rfl
  -- A degree cast on the source commutes with flat pullback.
  have hcastG : ∀ {a b : ℤ} (h : a = b) (x : rationalChowGroup VG.X a),
      rationalChowFlatPullback hVW hVG p hp n hpn b (h ▸ x) =
        (congrArg (· + (n : ℤ)) h) ▸ rationalChowFlatPullback hVW hVG p hp n hpn a x := by
    intro a b h x
    cases h
    rfl
  have hcastH : ∀ {a b : ℤ} (h : a = b) (x : rationalChowGroup VH.X a),
      rationalChowFlatPullback hVW hVH q hq m hqm b (h ▸ x) =
        (congrArg (· + (m : ℤ)) h) ▸ rationalChowFlatPullback hVW hVH q hq m hqm a x := by
    intro a b h x
    cases h
    rfl
  -- Changing the dimension witness of a pullback changes nothing on a class.
  have hrank : ∀ (t : ℕ) (h : rW = t) (z : rationalChowGroup X.X e),
      HEq (rationalChowFlatPullback hVW hX πW hfW t (h ▸ hrW) e z)
        (rationalChowFlatPullback hVW hX πW hfW rW hrW e z) := by
    intro t h z
    cases h
    exact HEq.rfl
  set αG : rationalChowGroup X.X e :=
    rationalChowZeroSectionGysin X hX rG EG bundleG hVG hfG hrG e (heG ▸ cG) with hαG
  set αH : rationalChowGroup X.X e :=
    rationalChowZeroSectionGysin X hX rH EH bundleH hVH hfH hrH e (heH ▸ cH) with hαH
  -- the bundle pullbacks of the two Gysin classes are the given classes
  have hπGαG : rationalChowFlatPullback hVG hX πG hfG rG hrG e αG = heG ▸ cG := by
    rw [hαG, rationalChowZeroSectionGysin_def, ← LinearEquiv.ofBijective_apply]
    exact LinearEquiv.apply_symm_apply _ _
  have hπHαH : rationalChowFlatPullback hVH hX πH hfH rH hrH e αH = heH ▸ cH := by
    rw [hαH, rationalChowZeroSectionGysin_def, ← LinearEquiv.ofBijective_apply]
    exact LinearEquiv.apply_symm_apply _ _
  -- injectivity of the pullback along the common refinement
  apply (rationalChowVectorBundleHomotopy X hX rW EW bundleW hVW hfW hrW e).1
  -- the two composites and their functoriality data
  obtain ⟨hfg, hfgd, hcomp⟩ :=
    rationalChowFlatPullback_comp hVW hVG hX p πG hp hfG n rG hpn hrG e
  obtain ⟨hfh, hfhd, hfcomp⟩ :=
    rationalChowFlatPullback_comp hVW hVH hX q πH hq hfH m rH hqm hrH e
  -- 2-cell invariance identifies the composite with the projection of the common refinement
  have hisoG : rationalChowFlatPullback hVW hX
        (Over.homMk (p.left ≫ πG.left)
          (by rw [Category.assoc, Over.w πG, Over.w p]) : StackOver.Hom VW X)
        hfg (rG + n) hfgd e =
      rationalChowFlatPullback hVW hX πW hfW (rG + n) (hrWG ▸ hrW) e :=
    dmFlatPullbackIsoInvariance hVW hX _ _ hpX hfg hfW (rG + n) hfgd (hrWG ▸ hrW) e
  have hisoH : rationalChowFlatPullback hVW hX
        (Over.homMk (q.left ≫ πH.left)
          (by rw [Category.assoc, Over.w πH, Over.w q]) : StackOver.Hom VW X)
        hfh (rH + m) hfhd e =
      rationalChowFlatPullback hVW hX πW hfW (rH + m) (hrWH ▸ hrW) e :=
    dmFlatPullbackIsoInvariance hVW hX _ _ hqX hfh hfW (rH + m) hfhd (hrWH ▸ hrW) e
  -- the chain for the first class
  have sG1 : HEq (rationalChowFlatPullback hVW hX πW hfW rW hrW e αG)
      (rationalChowFlatPullback hVW hX πW hfW (rG + n) (hrWG ▸ hrW) e αG) :=
    (hrank (rG + n) hrWG αG).symm
  have sG2 : HEq (rationalChowFlatPullback hVW hX πW hfW (rG + n) (hrWG ▸ hrW) e αG)
      (rationalChowFlatPullback hVW hX
        (Over.homMk (p.left ≫ πG.left)
          (by rw [Category.assoc, Over.w πG, Over.w p]) : StackOver.Hom VW X)
        hfg (rG + n) hfgd e αG) :=
    heq_of_eq (congrArg (fun f => f αG) hisoG) |>.symm
  have sG3 : HEq (rationalChowFlatPullback hVW hX
        (Over.homMk (p.left ≫ πG.left)
          (by rw [Category.assoc, Over.w πG, Over.w p]) : StackOver.Hom VW X)
        hfg (rG + n) hfgd e αG)
      (rationalChowFlatPullback hVW hVG p hp n hpn (e + rG)
        (rationalChowFlatPullback hVG hX πG hfG rG hrG e αG)) :=
    (hreindex _ _).symm.trans (heq_of_eq (hcomp αG))
  have sG4 : HEq (rationalChowFlatPullback hVW hVG p hp n hpn (e + rG)
        (rationalChowFlatPullback hVG hX πG hfG rG hrG e αG))
      (rationalChowFlatPullback hVW hVG p hp n hpn (e + rG) (heG ▸ cG)) :=
    heq_of_eq (congrArg
      (fun y => rationalChowFlatPullback hVW hVG p hp n hpn (e + rG) y) hπGαG)
  have sG5 : HEq (rationalChowFlatPullback hVW hVG p hp n hpn (e + rG) (heG ▸ cG))
      ((congrArg (· + (n : ℤ)) heG) ▸ rationalChowFlatPullback hVW hVG p hp n hpn dG cG) :=
    heq_of_eq (hcastG heG cG)
  have sG6 : HEq ((congrArg (· + (n : ℤ)) heG) ▸
        rationalChowFlatPullback hVW hVG p hp n hpn dG cG)
      (rationalChowFlatPullback hVW hVG p hp n hpn dG cG) :=
    eqRec_heq _ _
  have sG7 : HEq (rationalChowFlatPullback hVW hVG p hp n hpn dG cG)
      ((by omega : dG + (n : ℤ) = dH + (m : ℤ)).symm ▸
        rationalChowFlatPullback hVW hVH q hq m hqm dH cH) :=
    heq_of_eq hCycle
  have sG8 : HEq ((by omega : dG + (n : ℤ) = dH + (m : ℤ)).symm ▸
        rationalChowFlatPullback hVW hVH q hq m hqm dH cH)
      (rationalChowFlatPullback hVW hVH q hq m hqm dH cH) :=
    eqRec_heq _ _
  have hG : HEq (rationalChowFlatPullback hVW hX πW hfW rW hrW e αG)
      (rationalChowFlatPullback hVW hVH q hq m hqm dH cH) :=
    sG1.trans (sG2.trans (sG3.trans (sG4.trans (sG5.trans (sG6.trans (sG7.trans sG8))))))
  -- the chain for the second class
  have sH1 : HEq (rationalChowFlatPullback hVW hX πW hfW rW hrW e αH)
      (rationalChowFlatPullback hVW hX πW hfW (rH + m) (hrWH ▸ hrW) e αH) :=
    (hrank (rH + m) hrWH αH).symm
  have sH2 : HEq (rationalChowFlatPullback hVW hX πW hfW (rH + m) (hrWH ▸ hrW) e αH)
      (rationalChowFlatPullback hVW hX
        (Over.homMk (q.left ≫ πH.left)
          (by rw [Category.assoc, Over.w πH, Over.w q]) : StackOver.Hom VW X)
        hfh (rH + m) hfhd e αH) :=
    heq_of_eq (congrArg (fun f => f αH) hisoH) |>.symm
  have sH3 : HEq (rationalChowFlatPullback hVW hX
        (Over.homMk (q.left ≫ πH.left)
          (by rw [Category.assoc, Over.w πH, Over.w q]) : StackOver.Hom VW X)
        hfh (rH + m) hfhd e αH)
      (rationalChowFlatPullback hVW hVH q hq m hqm (e + rH)
        (rationalChowFlatPullback hVH hX πH hfH rH hrH e αH)) :=
    (hreindex _ _).symm.trans (heq_of_eq (hfcomp αH))
  have sH4 : HEq (rationalChowFlatPullback hVW hVH q hq m hqm (e + rH)
        (rationalChowFlatPullback hVH hX πH hfH rH hrH e αH))
      (rationalChowFlatPullback hVW hVH q hq m hqm (e + rH) (heH ▸ cH)) :=
    heq_of_eq (congrArg
      (fun y => rationalChowFlatPullback hVW hVH q hq m hqm (e + rH) y) hπHαH)
  have sH5 : HEq (rationalChowFlatPullback hVW hVH q hq m hqm (e + rH) (heH ▸ cH))
      ((congrArg (· + (m : ℤ)) heH) ▸ rationalChowFlatPullback hVW hVH q hq m hqm dH cH) :=
    heq_of_eq (hcastH heH cH)
  have sH6 : HEq ((congrArg (· + (m : ℤ)) heH) ▸
        rationalChowFlatPullback hVW hVH q hq m hqm dH cH)
      (rationalChowFlatPullback hVW hVH q hq m hqm dH cH) :=
    eqRec_heq _ _
  have hH : HEq (rationalChowFlatPullback hVW hX πW hfW rW hrW e αH)
      (rationalChowFlatPullback hVW hVH q hq m hqm dH cH) :=
    sH1.trans (sH2.trans (sH3.trans (sH4.trans (sH5.trans sH6))))
  exact eq_of_heq (hG.trans hH.symm)

end HodgeAtoms.Stack


