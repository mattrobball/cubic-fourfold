module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.fixedSourceGlobalLiftTorsorActionLaw.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.isAffineChartDerivationAction

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
  HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening

/-- A specified global lift is the translate of another if and only if their
restrictions agree after applying the canonical derivation on each scheme chart. -/
theorem fixedSourceLift_vadd_iff_restrict
    {S Y T T' : Scheme.{u}} [IsAffine T] [IsAffine T']
    (i : T ⟶ T') (hi : Thickening i) (b' : T' ⟶ S)
    (q : Y ⟶ S) [Smooth q] {X X' : AlgSpace.{u}}
    (j : X ⟶ X') (π : X ⟶ AlgSpace.ofScheme.obj T)
    (π' : X' ⟶ AlgSpace.ofScheme.obj T')
    (square : IsPullback j π π' (AlgSpace.ofScheme.map i))
    (flat : HoldsViaSome @Flat π'.hom)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map (i ≫ b'))
    (torsor : AddTorsor
      (Sheaf.H ((SheafOfModules.toSheaf (O X)).obj
        (coefficientSheaf q (i ≫ b') ((Scheme.Modules.pullback i).obj i.ker.sheaf)
          (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf)
          X (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf)) 0)
      {g : X' ⟶ AlgSpace.ofScheme.obj Y //
        j ≫ g = f ∧ g ≫ AlgSpace.ofScheme.map q = π' ≫ AlgSpace.ofScheme.map b'})
    (law : fixedSourceGlobalLiftTorsorActionLaw i hi b' q j π π' square f hf torsor) :
      let Lift := {g : X' ⟶ AlgSpace.ofScheme.obj Y //
        j ≫ g = f ∧ g ≫ AlgSpace.ofScheme.map q = π' ≫ AlgSpace.ofScheme.map b'}
      let p := AlgSpace.ofScheme.map q
      let X₀ := Over.mk (π ≫ AlgSpace.ofScheme.map (i ≫ b'))
      let X₁ := Over.mk (π' ≫ AlgSpace.ofScheme.map b')
      let f₀ : X₀ ⟶ Over.mk p := Over.homMk f hf
      let j₀ : X₀ ⟶ X₁ := Over.homMk j (by
        change j ≫ π' ≫ AlgSpace.ofScheme.map b' = π ≫ AlgSpace.ofScheme.map (i ≫ b')
        rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, square.w])
      let hj := squareZeroBaseChange_nilpotent i hi j π π' square
      let restrictLifts := Equiv.ofBijective _ (HodgeAtoms.sheaf_of_local_lifts p f₀ j₀ hj).2
      let asOver (g : Lift) : {g' : X₁ ⟶ Over.mk p // j₀ ≫ g' = f₀} :=
        ⟨Over.homMk g.val g.property.2, Over.OverMorphism.ext g.property.1⟩
      let F := (SheafOfModules.toSheaf (O X)).obj
        (coefficientSheaf q (i ≫ b') ((Scheme.Modules.pullback i).obj i.ker.sheaf)
          (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf)
          X (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf)
      let toSections (D : Sheaf.H F 0) :=
        AddCommGrpCat.uliftZMultiplesAddEquiv _
          ((constantSheafΓAdj (Et X) AddCommGrpCat.{u + 1}).homEquiv _ F
            (Abelian.Ext.addEquiv₀ D))
      let ChartsX := InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)
      letI := torsor
      let P := canonicalDerivationPseudoTorsor i hi b' q j π π' square flat f hf
      let e := canonicalDerivationPseudoTorsor_sheaf i hi b' q j π π' square flat f hf
      ∀ (g k : Lift) (D : Sheaf.H F 0), D +ᵥ g = k ↔ ∀ V : ChartsX,
        let toLocal := Equiv.cast (congrArg
          (fun Q : Sheaf (Et X) (Type (u + 1)) => Q.obj.obj (op V)) e)
        let DV := F.ΓRes (op V) (toSections D)
        let a := abelianSheafToGrpSheafObjEquiv F (op V) (.ofAdd DV)
        (restrictLifts (asOver k)).val (op V) =
          toLocal (a • toLocal.symm ((restrictLifts (asOver g)).val (op V))) := by
  intro Lift p X₀ X₁ f₀ j₀ hj restrictLifts asOver F toSections ChartsX P e g k D
  have h := (fixedSourceGlobalLiftTorsorActionLaw_iff i hi b' q j π π' square f hf torsor).mp
    law P e (affineChartSquareZeroLiftAction_chartFormula i hi b' q j π π' square flat f hf) g D
  constructor
  · rintro rfl
    exact h
  · intro hk
    have hsec : restrictLifts (asOver (D +ᵥ g)) = restrictLifts (asOver k) := by
      apply Subtype.ext
      funext V
      exact (h V.unop).trans (hk V.unop).symm
    exact Subtype.ext (congrArg Over.Hom.left (congrArg Subtype.val (restrictLifts.injective hsec)))

end HodgeAtoms.Stack
