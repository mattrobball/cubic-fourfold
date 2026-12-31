module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj
import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj.masterExceptionalProj_left
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "D[" X "," I "]" =>
  Over.mk ((I).exceptionalDivisor.subschemeι ≫ (Bl[X,I]).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Dhat[" X "," I "]" =>
  Over.mk (((masterBlowupCentre X I).exceptionalDivisor).subschemeι ≫
    (masterBlowupCentre X I).blowUpπ ≫ (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- The ordinary exceptional divisor maps to the deformation exceptional divisor over
the special fibre, compatibly with the projections to the centre, and the resulting
square is cartesian. -/
theorem kirwanExceptionalZeroDivisorSquare
    (X : Over S) (I : X.left.IdealSheafData)
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ)⟩) :
    ∃ b : I.exceptionalDivisor.subscheme ⟶
        (masterBlowupCentre X I).exceptionalDivisor.subscheme,
      b ≫ (masterBlowupCentre X I).exceptionalDivisor.subschemeι =
        I.exceptionalDivisor.subschemeι ≫
          (g.special.left ≫ eqToHom (masterBlowup_left X I)) ∧
      b ≫ ((masterExceptionalProj (X ⊗ Pline) C[X,I]).left ≫ g.centerIso.hom) =
        (masterExceptionalProj X I).left ∧
      CategoryTheory.IsPullback I.exceptionalDivisor.subschemeι b
        (g.special.left ≫ eqToHom (masterBlowup_left X I))
        (masterBlowupCentre X I).exceptionalDivisor.subschemeι := by
  let f := g.special.left ≫ eqToHom (masterBlowup_left X I)
  have hf : C[X,I].exceptionalDivisor.comap f = I.exceptionalDivisor :=
    g.special_exceptional
  have hle : C[X,I].exceptionalDivisor ≤ I.exceptionalDivisor.map f := by
    have h := Scheme.IdealSheafData.le_map_comap C[X,I].exceptionalDivisor f
    rw [hf] at h
    exact h
  let b := I.exceptionalDivisor.subschemeMap C[X,I].exceptionalDivisor f hle
  have hb : b ≫ C[X,I].exceptionalDivisor.subschemeι =
      I.exceptionalDivisor.subschemeι ≫ f :=
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
  refine ⟨b, hb, ?_, ?_⟩
  · -- Compatibility with the projections to the centre, by cancelling `I.subschemeι`.
    have hfst : (lift (𝟙 X) (toUnit X ≫ scalingActionEndpoint (0 : Fin 2))).left ≫
        (fst X Pline).left = 𝟙 X.left := by
      rw [← Over.comp_left, lift_fst, Over.id_left]
    have centerOver : g.centerIso.hom ≫ I.subschemeι =
        C[X,I].subschemeι ≫ (fst X Pline).left := by
      simpa only [Category.assoc, hfst, Category.comp_id] using
        congrArg (fun u => u ≫ (fst X Pline).left) g.centerIso_over
    have hπhat' : ((((C[X,I].comapIso C[X,I].blowUpπ).hom ≫
          Limits.pullback.snd C[X,I].blowUpπ C[X,I].subschemeι) ≫ g.centerIso.hom)) ≫
        I.subschemeι =
        C[X,I].exceptionalDivisor.subschemeι ≫ C[X,I].blowUpπ ≫ (fst X Pline).left := by
      have hs : Limits.pullback.snd C[X,I].blowUpπ C[X,I].subschemeι ≫
            g.centerIso.hom ≫ I.subschemeι =
          Limits.pullback.fst C[X,I].blowUpπ C[X,I].subschemeι ≫ C[X,I].blowUpπ ≫
            (fst X Pline).left := by
        rw [centerOver, ← Category.assoc, ← Limits.pullback.condition, Category.assoc]
      have h1 : (C[X,I].comapIso C[X,I].blowUpπ).hom ≫
          Limits.pullback.fst C[X,I].blowUpπ C[X,I].subschemeι =
          C[X,I].exceptionalDivisor.subschemeι := by
        rw [Scheme.IdealSheafData.comapIso_hom_fst]
        rfl
      simp only [Category.assoc]
      rw [hs, ← Category.assoc _ _ (C[X,I].blowUpπ ≫ (fst X Pline).left), h1] <;> try rfl
    have hπhat : ((masterExceptionalProj (X ⊗ Pline) C[X,I]).left ≫
          g.centerIso.hom) ≫ I.subschemeι =
        C[X,I].exceptionalDivisor.subschemeι ≫ C[X,I].blowUpπ ≫ (fst X Pline).left := by
      rw [← masterExceptionalProj_left] at hπhat'
      exact hπhat'
    have hπ0' : ((I.comapIso I.blowUpπ).hom ≫
          Limits.pullback.snd I.blowUpπ I.subschemeι) ≫ I.subschemeι =
        I.exceptionalDivisor.subschemeι ≫ I.blowUpπ := by
      rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc,
        Scheme.IdealSheafData.comapIso_hom_fst]
      rfl
    have hπ0 : (masterExceptionalProj X I).left ≫ I.subschemeι =
        I.exceptionalDivisor.subschemeι ≫ I.blowUpπ := by
      rw [← masterExceptionalProj_left] at hπ0'
      exact hπ0'
    have hspec : f ≫ C[X,I].blowUpπ = I.blowUpπ ≫
        (lift (𝟙 X) (toUnit X ≫ scalingActionEndpoint (0 : Fin 2))).left := by
      have h := congrArg Over.Hom.left g.special_over
      simp only [Over.comp_left, Over.homMk_left] at h
      rw [masterBlowupBlowdown_left] at h
      show (g.special.left ≫ eqToHom (masterBlowup_left X I)) ≫ C[X,I].blowUpπ = _
      rw [Category.assoc]
      exact h
    apply (cancel_mono I.subschemeι).1
    rw [Category.assoc b
        ((masterExceptionalProj (X ⊗ Pline) C[X,I]).left ≫ g.centerIso.hom)
        I.subschemeι, hπhat,
      ← Category.assoc b C[X,I].exceptionalDivisor.subschemeι
        (C[X,I].blowUpπ ≫ (fst X Pline).left), hb,
      Category.assoc I.exceptionalDivisor.subschemeι f
        (C[X,I].blowUpπ ≫ (fst X Pline).left),
      ← Category.assoc f C[X,I].blowUpπ (fst X Pline).left, hspec,
      Category.assoc I.blowUpπ
        (lift (𝟙 X) (toUnit X ≫ scalingActionEndpoint (0 : Fin 2))).left
        (fst X Pline).left, hfst, Category.comp_id, hπ0]
  · exact AlgebraicGeometry.isPullback_of_isClosedImmersion _ _ _ _ hb.symm
      (by rw [Scheme.IdealSheafData.ker_subschemeι,
        Scheme.IdealSheafData.ker_subschemeι, hf])

/-- The scheme exceptional square of `kirwanExceptionalZeroDivisorSquare` on complex
points: the lifted map is equivariant, the special inclusion is equivariant, the
exceptional inclusions intertwine along it, and the deformation projection to the
centre (composed with the centre identification) agrees with the ordinary projection
after the lift. -/
@[blueprint "kirwan_exceptional_points_square"]
theorem kirwanExceptionalPointsSquare
    (X : Over S) (I : X.left.IdealSheafData)
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ)⟩)
    (h : DegenerationHyperplaneClasses g) :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    letI := g.exceptionalAction
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Dhat[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Dhat[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul Dhat[X,I]
    letI : MulAction ℂˣ (ComplexPoint D[X,I]) :=
      { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    letI : ContinuousSMul ℂˣ (ComplexPoint D[X,I]) := ⟨continuous_snd⟩
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) := ⟨continuous_snd⟩
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) := ⟨continuous_snd⟩
    let jOrd : D[X,I] ⟶ Bl[X,I] := Over.homMk I.exceptionalDivisor.subschemeι rfl
    let πOrd : D[X,I] ⟶ Z[X,I] := masterExceptionalProj X I
    ∃ (bTop : C(ComplexPoint D[X,I], ComplexPoint Dhat[X,I]))
      (hb : ∀ (t : ℂˣ) (y : ComplexPoint D[X,I]), bTop (t • y) = t • bTop y)
      (hf : ∀ (t : ℂˣ) (x : ComplexPoint Bl[X,I]),
        Point.continuousMap g.special (t • x) = t • Point.continuousMap g.special x)
      (πhatSch : Dhat[X,I] ⟶ Z[X,I])
      (hπhatSch : ∀ (t : ℂˣ) (y : ComplexPoint Dhat[X,I]),
        Point.continuousMap πhatSch (t • y) = t • Point.continuousMap πhatSch y),
      (∀ y : ComplexPoint D[X,I],
        Point.continuousMap (masterBlowupExceptionalι X I) (bTop y) =
          Point.continuousMap g.special (Point.continuousMap jOrd y)) ∧
      (∀ y : ComplexPoint D[X,I],
        Point.continuousMap πhatSch (bTop y) = Point.continuousMap πOrd y) ∧
      πhatSch ≫ (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) =
        masterBlowupExceptionalι X I ≫
          (masterBlowupBlowdown X I ≫ fst X Pline) := by
  dsimp only []
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI := g.exceptionalAction
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Dhat[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint Dhat[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul Dhat[X,I]
  letI : MulAction ℂˣ (ComplexPoint D[X,I]) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint D[X,I]) := ⟨continuous_snd⟩
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) := ⟨continuous_snd⟩
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) := ⟨continuous_snd⟩
  obtain ⟨b, hb1, hb2, -⟩ := kirwanExceptionalZeroDivisorSquare X I g
  have centerOver : g.centerIso.hom ≫ I.subschemeι =
      C[X,I].subschemeι ≫ (fst X Pline).left := by
    have hfst : (lift (𝟙 X) (toUnit X ≫ scalingActionEndpoint (0 : Fin 2))).left ≫
        (fst X Pline).left = 𝟙 X.left := by
      rw [← Over.comp_left, lift_fst, Over.id_left]
    simpa only [Category.assoc, hfst, Category.comp_id] using
      congrArg (fun u => u ≫ (fst X Pline).left) g.centerIso_over
  have hπhatLeft : ((masterExceptionalProj (X ⊗ Pline) C[X,I]).left ≫
        g.centerIso.hom) ≫ I.subschemeι =
      C[X,I].exceptionalDivisor.subschemeι ≫ C[X,I].blowUpπ ≫ (fst X Pline).left := by
    have hπhat' : ((((C[X,I].comapIso C[X,I].blowUpπ).hom ≫
          Limits.pullback.snd C[X,I].blowUpπ C[X,I].subschemeι) ≫ g.centerIso.hom)) ≫
        I.subschemeι =
        C[X,I].exceptionalDivisor.subschemeι ≫ C[X,I].blowUpπ ≫ (fst X Pline).left := by
      have hs : Limits.pullback.snd C[X,I].blowUpπ C[X,I].subschemeι ≫
            g.centerIso.hom ≫ I.subschemeι =
          Limits.pullback.fst C[X,I].blowUpπ C[X,I].subschemeι ≫ C[X,I].blowUpπ ≫
            (fst X Pline).left := by
        rw [centerOver, ← Category.assoc, ← Limits.pullback.condition, Category.assoc]
      have h1 : (C[X,I].comapIso C[X,I].blowUpπ).hom ≫
          Limits.pullback.fst C[X,I].blowUpπ C[X,I].subschemeι =
          C[X,I].exceptionalDivisor.subschemeι := by
        rw [Scheme.IdealSheafData.comapIso_hom_fst]
        rfl
      simp only [Category.assoc]
      rw [hs, ← Category.assoc _ _ (C[X,I].blowUpπ ≫ (fst X Pline).left), h1] <;> try rfl
    rw [← masterExceptionalProj_left] at hπhat'
    exact hπhat'
  let πhatSch : Dhat[X,I] ⟶ Z[X,I] := Over.homMk
    ((masterExceptionalProj (X ⊗ Pline) C[X,I]).left ≫ g.centerIso.hom) (by
      change (((masterExceptionalProj (X ⊗ Pline) C[X,I]).left ≫ g.centerIso.hom) ≫
        I.subschemeι) ≫ X.hom =
        C[X,I].exceptionalDivisor.subschemeι ≫ C[X,I].blowUpπ ≫ (X ⊗ Pline).hom
      rw [hπhatLeft]
      simp only [Category.assoc]
      rw [(fst X Pline).w])
  have hπhatId : πhatSch ≫ (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) =
      masterBlowupExceptionalι X I ≫
        (masterBlowupBlowdown X I ≫ fst X Pline) := by
    apply Over.OverMorphism.ext
    change ((masterExceptionalProj (X ⊗ Pline) C[X,I]).left ≫ g.centerIso.hom) ≫
        I.subschemeι =
      (masterBlowupExceptionalι X I).left ≫
        ((masterBlowupBlowdown X I).left ≫ (fst X Pline).left)
    rw [hπhatLeft, masterBlowupExceptionalι_left, masterBlowupBlowdown_left]
    simp only [Category.assoc]
    rw [← Category.assoc (eqToHom (masterBlowup_left X I).symm)
      (eqToHom (masterBlowup_left X I)) (C[X,I].blowUpπ ≫ (fst X Pline).left),
      eqToHom_trans, eqToHom_refl, Category.id_comp]
  let bOver : D[X,I] ⟶ Dhat[X,I] := Over.homMk b (by
    change b ≫ (C[X,I].exceptionalDivisor.subschemeι ≫ C[X,I].blowUpπ ≫
        (X ⊗ Pline).hom) =
      I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ X.hom
    have hspec : g.special.left ≫ (masterBlowupBlowdown X I).left =
        I.blowUpπ ≫ (lift (𝟙 X) (toUnit X ≫ scalingActionEndpoint (0 : Fin 2))).left := by
      have hh := congrArg Over.Hom.left g.special_over
      simpa only [Over.comp_left, Over.homMk_left] using hh
    rw [← Category.assoc b C[X,I].exceptionalDivisor.subschemeι
      (C[X,I].blowUpπ ≫ (X ⊗ Pline).hom), hb1]
    simp only [Category.assoc]
    rw [← Category.assoc (eqToHom (masterBlowup_left X I)) C[X,I].blowUpπ
        (X ⊗ Pline).hom,
      ← masterBlowupBlowdown_left,
      ← Category.assoc g.special.left (masterBlowupBlowdown X I).left (X ⊗ Pline).hom,
      hspec,
      Category.assoc I.blowUpπ
        (lift (𝟙 X) (toUnit X ≫ scalingActionEndpoint (0 : Fin 2))).left (X ⊗ Pline).hom,
      (lift (𝟙 X) (toUnit X ≫ scalingActionEndpoint (0 : Fin 2))).w])
  have hsquare : bOver ≫ masterBlowupExceptionalι X I =
      (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]) ≫
        g.special := by
    apply Over.OverMorphism.ext
    change b ≫ (masterBlowupExceptionalι X I).left =
      I.exceptionalDivisor.subschemeι ≫ g.special.left
    rw [masterBlowupExceptionalι_left, ← Category.assoc, hb1]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hcenter : bOver ≫ πhatSch = masterExceptionalProj X I := by
    apply Over.OverMorphism.ext
    change b ≫ ((masterExceptionalProj (X ⊗ Pline) C[X,I]).left ≫ g.centerIso.hom) =
      (masterExceptionalProj X I).left
    exact hb2
  let bTop : C(ComplexPoint D[X,I], ComplexPoint Dhat[X,I]) :=
    Point.continuousMap bOver
  have hjb : ∀ y : ComplexPoint D[X,I],
      Point.continuousMap (masterBlowupExceptionalι X I) (bTop y) =
        Point.continuousMap g.special
          (Point.continuousMap
            (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]) y) := by
    intro y
    exact congrArg (fun u => Point.map u y) hsquare
  have hcompat : ∀ y : ComplexPoint D[X,I],
      Point.continuousMap πhatSch (bTop y) =
        Point.continuousMap (masterExceptionalProj X I) y := by
    intro y
    exact congrArg (fun u => Point.map u y) hcenter
  have hf : ∀ (t : ℂˣ) (x : ComplexPoint Bl[X,I]),
      Point.continuousMap g.special (t • x) =
        t • Point.continuousMap g.special x := by
    intro t x
    have hfixpt : t • Point.map g.special x = Point.map g.special x := by
      let incl : Bl[X,I] ⟶ (X ⨿ Bl[X,I]) ⨿ Z[X,I] :=
        Limits.coprod.inr ≫ Limits.coprod.inl
      let components := Limits.coprod.desc
        (Limits.coprod.desc g.infinityComponent g.special) g.centerComponent
      have : IsClosedImmersion components.left := g.fixed_closed
      have : Mono components := Over.mono_of_mono_left components
      have hincl : incl ≫ components = g.special := by simp [incl, components]
      have hfixed := (g.fixed_universal (Bl[X,I]) g.special).mpr
        ⟨incl, hincl, fun f hf => (cancel_mono components).mp (hf.trans hincl.symm)⟩
      change (Grp.X T ◁ g.special) ≫
          ModObj.smul (M := Grp.X T) (X := W[X,I]) =
        snd (Grp.X T) (Bl[X,I]) ≫ g.special at hfixed
      change lift (ClosedPointAction.pointsEquiv.symm t) (x ≫ g.special) ≫
          ModObj.smul (M := Grp.X T) (X := W[X,I]) = x ≫ g.special
      simpa only [Category.assoc, lift_whiskerLeft_assoc, lift_snd_assoc] using
        congrArg (fun f => lift (ClosedPointAction.pointsEquiv.symm t) x ≫ f) hfixed
    exact hfixpt.symm
  letI : MulAction ℂˣ (ComplexPoint X) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint X) := ⟨continuous_snd⟩
  have hφdef : ∀ (t : ℂˣ) (w : ComplexPoint W[X,I]),
      Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline) (t • w) =
        Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline) w := by
    let lineAction := projectiveLineChartAction (k := ℂ) (index := Fin 1)
    let a := projectiveLineScalingProductAction X lineAction
    intro t w
    change Point.map (masterBlowupBlowdown X I ≫ fst X Pline) (t • w) =
      Point.map (masterBlowupBlowdown X I ≫ fst X Pline) w
    change (lift (ClosedPointAction.pointsEquiv.symm t) w ≫ g.action.smul) ≫
        masterBlowupBlowdown X I ≫ fst X Pline =
      w ≫ masterBlowupBlowdown X I ≫ fst X Pline
    have he : g.action.smul ≫ masterBlowupBlowdown X I =
        ((T).X ◁ masterBlowupBlowdown X I) ≫ a.smul :=
      (g.blowdown_equivariant).smul_hom
    have ha : a.smul ≫ fst X Pline =
        snd (T).X (X ⊗ Pline) ≫ fst X Pline := by
      change projectiveLineScalingProductMorphism X lineAction ≫ fst X Pline = _
      rw [projectiveLineScalingProductMorphism_def]
      exact CartesianMonoidalCategory.lift_fst _ _
    calc (lift (ClosedPointAction.pointsEquiv.symm t) w ≫ g.action.smul) ≫
          masterBlowupBlowdown X I ≫ fst X Pline =
        lift (ClosedPointAction.pointsEquiv.symm t) w ≫
          (g.action.smul ≫ masterBlowupBlowdown X I) ≫ fst X Pline := by
          simp only [Category.assoc]
      _ = w ≫ masterBlowupBlowdown X I ≫ fst X Pline := by
          rw [he]
          simp only [Category.assoc, ha, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
            CartesianMonoidalCategory.lift_snd_assoc]
  haveI : Mono (masterBlowupExceptionalι X I).left := by
    rw [masterBlowupExceptionalι_left]
    infer_instance
  haveI : Mono (masterBlowupExceptionalι X I) := Over.mono_of_mono_left _
  haveI : Mono (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) :=
    Over.mono_of_mono_left _
  have hb : ∀ (t : ℂˣ) (y : ComplexPoint D[X,I]), bTop (t • y) = t • bTop y := by
    intro t y
    apply AlgebraicGeometry.ComplexPoint.map_injective_of_mono
      (masterBlowupExceptionalι X I)
    calc Point.map (masterBlowupExceptionalι X I) (bTop (t • y))
        = Point.map (masterBlowupExceptionalι X I) (bTop y) := rfl
      _ = Point.continuousMap g.special
            (Point.continuousMap
              (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]) y) :=
          hjb y
      _ = t • Point.continuousMap g.special
            (Point.continuousMap
              (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]) y) :=
          hf t _
      _ = t • Point.continuousMap (masterBlowupExceptionalι X I) (bTop y) := by
          rw [hjb y]
      _ = Point.map (masterBlowupExceptionalι X I) (t • bTop y) :=
          (h.analyticInclusion_equivariant t (bTop y)).symm
  have hπhatSch : ∀ (t : ℂˣ) (y : ComplexPoint Dhat[X,I]),
      Point.continuousMap πhatSch (t • y) = t • Point.continuousMap πhatSch y := by
    intro t y
    have hkey : Point.map (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X)
        (Point.map πhatSch (t • y)) =
      Point.map (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) (Point.map πhatSch y) := by
      have e1 : Point.map (πhatSch ≫ (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X)) (t • y) =
          Point.map (πhatSch ≫ (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X)) y := by
        rw [hπhatId]
        change Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline)
            (Point.continuousMap (masterBlowupExceptionalι X I) (t • y)) =
          Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline)
            (Point.continuousMap (masterBlowupExceptionalι X I) y)
        rw [h.analyticInclusion_equivariant, hφdef]
      exact e1
    apply AlgebraicGeometry.ComplexPoint.map_injective_of_mono
      (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X)
    exact hkey
  exact ⟨bTop, hb, hf, πhatSch, hπhatSch, hjb, hcompat, hπhatId⟩

end HodgeAtoms
