module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_canonical_degree_one
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_flat_cartesian_comparison
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.InternalHom

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "Total" F:arg =>
  Functor.obj (MorphismProperty.Over.forget _ _ _) (Functor.obj (totalSpaceScheme _) F)
set_option quotPrecheck false in
local notation "Form" i:arg T:arg c:arg =>
  (show Functor.obj (Scheme.Modules.pullback (Over.hom T)) (Scheme.Hom.conormal i).obj ⟶
      Functor.obj (Scheme.Modules.pullback (Over.hom T)) (𝟙_ (Scheme.Modules _)) from
    NatTrans.app (normalConeCanonicalDegreeOne i) (op T) c)

section

variable {U P U' P' : Scheme.{u}} {i : U ⟶ P} {i' : U' ⟶ P'} {g : U' ⟶ U} {r : P' ⟶ P}
  [IsClosedImmersion i] [IsClosedImmersion i'] [Flat r] (sq : IsPullback i' g r i)
  {W : FiniteLocallyFreeSheaf U} {W' : FiniteLocallyFreeSheaf U'}
  {d : i.conormal.obj ⟶ W.obj} {d' : i'.conormal.obj ⟶ W'.obj}
  (β : (Scheme.Modules.pullback g).obj W.obj ≅ W'.obj)
  (hsquare : (Scheme.Modules.pullback g).map d ≫ β.hom = conormalCartesianMap sq ≫ d')
  (q : (Over.map g).obj (Over.mk i'.normalConeToBase) ⟶ Over.mk i.normalConeToBase)
  (hq : ∀ (T : Over U') (c : T ⟶ Over.mk i'.normalConeToBase),
    let T₀ := (Over.map g).obj T
    let c₀ := (Over.map g).map c ≫ q
    let z : (PB T₀).obj i.conormal.obj ⟶ (PB T₀).obj (UnitModule U) :=
      relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal T₀
          (c₀ ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver) ≫
        (Scheme.Modules.pullbackObjUnitIso T₀.hom).inv
    let z' : (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') :=
      relativeSpecSymmetricAlgebraPullbackHomEquiv i'.conormal T
          (c ≫ (MorphismProperty.Over.forget _ _ U').map i'.normalConeToNormalSheafOver) ≫
        (Scheme.Modules.pullbackObjUnitIso T.hom).inv
    z ≫ (Scheme.Modules.pullbackComp T.hom g).inv.app (UnitModule U) ≫
      (PB T).map (Scheme.Modules.pullbackObjUnitIso g).hom =
    (Scheme.Modules.pullbackComp T.hom g).inv.app i.conormal.obj ≫
      (PB T).map (conormalCartesianMap sq) ≫ z')

include hsquare hq

/-- Along a flat cartesian square, a translation identity between points of the two normal
cones holds on the source exactly when it holds for the images on the target. -/
theorem normalConeTangentTranslation_flat_iff (T : Over U')
    (v : (Over.map g).obj T ⟶ Total (FiniteLocallyFreeSheaf.dual W))
    (v' : T ⟶ Total (FiniteLocallyFreeSheaf.dual W'))
    (hv : totalSpaceDualHomEquiv W ((Over.map g).obj T) v =
      (Scheme.Modules.pullbackComp T.hom g).inv.app W.obj ≫
        (PB T).map β.hom ≫ totalSpaceDualHomEquiv W' T v')
    (c c₁ : T ⟶ Over.mk i'.normalConeToBase) :
    Form i' T c₁ =
        ((PB T).map d' ≫ totalSpaceDualHomEquiv W' T v' ≫
          (Scheme.Modules.pullbackObjUnitIso T.hom).inv) + Form i' T c ↔
      Form i ((Over.map g).obj T) ((Over.map g).map c₁ ≫ q) =
        ((PB ((Over.map g).obj T)).map d ≫
            totalSpaceDualHomEquiv W ((Over.map g).obj T) v ≫
            (Scheme.Modules.pullbackObjUnitIso ((Over.map g).obj T).hom).inv) +
          Form i ((Over.map g).obj T) ((Over.map g).map c ≫ q) := by
  have : IsIso (conormalCartesianMap sq) := (normalConeFlatCartesianComparison sq).1
  let A := (Scheme.Modules.pullbackComp T.hom g).inv.app i.conormal.obj ≫
    (PB T).map (conormalCartesianMap sq)
  let B := (Scheme.Modules.pullbackComp T.hom g).inv.app (UnitModule U) ≫
    (PB T).map (Scheme.Modules.pullbackObjUnitIso g).hom
  have : IsIso A := IsIso.comp_isIso' (NatIso.inv_app_isIso _ _)
    ((PB T).mapIso (asIso (conormalCartesianMap sq))).isIso_hom
  have : IsIso B := IsIso.comp_isIso' (NatIso.inv_app_isIso _ _)
    ((PB T).mapIso (Scheme.Modules.pullbackObjUnitIso g)).isIso_hom
  have hu : (Scheme.Modules.pullbackObjUnitIso ((Over.map g).obj T).hom).inv ≫ B =
      (Scheme.Modules.pullbackObjUnitIso T.hom).inv :=
    (Iso.inv_comp_eq _).2 ((Iso.eq_comp_inv _).2
      ((Category.assoc _ _ _).trans (Scheme.Modules.pullbackObjUnitIso_comp T.hom g)))
  have hδ : ((PB ((Over.map g).obj T)).map d ≫
        totalSpaceDualHomEquiv W ((Over.map g).obj T) v ≫
        (Scheme.Modules.pullbackObjUnitIso ((Over.map g).obj T).hom).inv) ≫ B =
      A ≫ ((PB T).map d' ≫ totalSpaceDualHomEquiv W' T v' ≫
        (Scheme.Modules.pullbackObjUnitIso T.hom).inv) := by
    have hnat : (PB ((Over.map g).obj T)).map d ≫
          (Scheme.Modules.pullbackComp T.hom g).inv.app W.obj =
        (Scheme.Modules.pullbackComp T.hom g).inv.app i.conormal.obj ≫
          (PB T).map ((Scheme.Modules.pullback g).map d) :=
      (Scheme.Modules.pullbackComp T.hom g).inv.naturality d
    have hmap : (PB T).map ((Scheme.Modules.pullback g).map d) ≫ (PB T).map β.hom =
        (PB T).map (conormalCartesianMap sq) ≫ (PB T).map d' := by
      exact ((PB T).map_comp _ _).symm.trans
        ((congrArg (PB T).map hsquare).trans ((PB T).map_comp _ _))
    rw [hv]
    simp only [A, Category.assoc]
    rw [hu, reassoc_of% hnat, reassoc_of% hmap]
  have hq' : ∀ x : T ⟶ Over.mk i'.normalConeToBase,
      Form i ((Over.map g).obj T) ((Over.map g).map x ≫ q) ≫ B = A ≫ Form i' T x := by
    intro x
    have h := hq T x
    dsimp only at h
    rw [← normalConeCanonicalDegreeOne_app i, ← normalConeCanonicalDegreeOne_app i'] at h
    exact h.trans (Category.assoc _ _ _).symm
  have h₁ := hq' c₁
  have h₀ := hq' c
  refine (cancel_epi A).symm.trans (Iff.trans ?_ (cancel_mono B))
  rw [Preadditive.comp_add, Preadditive.add_comp, ← h₁, ← h₀, ← hδ]

/-- Translated points of normal cones pass along a flat cartesian square from the target to
the source. -/
theorem normalConeTangentPoints_flat
    (hpb : IsPullback q.left (Over.mk i'.normalConeToBase).hom
      (Over.mk i.normalConeToBase).hom g)
    (hpts : ∀ (T : Over U) (v : T ⟶ Total (FiniteLocallyFreeSheaf.dual W))
      (c : T ⟶ Over.mk i.normalConeToBase), ∃ c₁ : T ⟶ Over.mk i.normalConeToBase,
        Form i T c₁ = ((PB T).map d ≫ totalSpaceDualHomEquiv W T v ≫
          (Scheme.Modules.pullbackObjUnitIso T.hom).inv) + Form i T c)
    (T : Over U') (v' : T ⟶ Total (FiniteLocallyFreeSheaf.dual W'))
    (c : T ⟶ Over.mk i'.normalConeToBase) :
    ∃ c₁ : T ⟶ Over.mk i'.normalConeToBase,
      Form i' T c₁ = ((PB T).map d' ≫ totalSpaceDualHomEquiv W' T v' ≫
        (Scheme.Modules.pullbackObjUnitIso T.hom).inv) + Form i' T c := by
  let v := (totalSpaceDualHomEquiv W ((Over.map g).obj T)).symm
    ((Scheme.Modules.pullbackComp T.hom g).inv.app W.obj ≫
      (PB T).map β.hom ≫ totalSpaceDualHomEquiv W' T v')
  obtain ⟨x, hx⟩ := hpts ((Over.map g).obj T) v ((Over.map g).map c ≫ q)
  have hw : x.left ≫ i.normalConeToBase = T.hom ≫ g := Over.w x
  let c₁ : T ⟶ Over.mk i'.normalConeToBase :=
    Over.homMk (hpb.lift x.left T.hom hw) (hpb.lift_snd _ _ _)
  have hc₁ : (Over.map g).map c₁ ≫ q = x :=
    Over.OverMorphism.ext (hpb.lift_fst _ _ _)
  refine ⟨c₁, (normalConeTangentTranslation_flat_iff sq β hsquare q hq T v v'
    (Equiv.apply_symm_apply _ _) c c₁).2 ?_⟩
  rw [hc₁]
  exact hx

end

end HodgeAtoms.Stack
