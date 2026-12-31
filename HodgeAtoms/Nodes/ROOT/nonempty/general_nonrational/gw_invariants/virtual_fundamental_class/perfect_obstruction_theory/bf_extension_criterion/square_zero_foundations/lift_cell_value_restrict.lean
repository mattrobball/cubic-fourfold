module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroLiftComparisonSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroFibreComparison
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.lift_pullback_point

/-!
# The value of a 2-cell restricted along a morphism of thickenings

Let `ρ : t ≅ i ≫ M` be a 2-cell over `i : T ⟶ T'`. Along a square from `j : U ⟶ U'` to `i` it gives a 2-cell from
`a ≫ t` to `j ≫ (b ≫ M)`. Its value on the universal points is the restriction of the value of `ρ`.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Fibre" X:max T:max => (StackInGroupoids.toSchPseudofunctor X).obj (.mk (op T))
set_option quotPrecheck false in
local notation "restrict" X:max i:max =>
  ((StackInGroupoids.toSchPseudofunctor X).map (Quiver.Hom.op i).toLoc).toFunctor
set_option quotPrecheck false in
local notation "component" p:max T:max => (Pseudofunctor.StrongTrans.app p (.mk (op T))).toFunctor
set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor
set_option quotPrecheck false in
local notation "TestPoint" g:max T:max =>
  (component g T).obj (ULift.up (Discrete.mk (𝟙 T)))

set_option hygiene false in
set_option quotPrecheck false in
/-- The value of a 2-cell `ρ : t ≅ i ≫ M` at the universal point of `T`, as a morphism to the restriction of
the value of `M` at the universal point of `T'`. -/
local notation "CellValue[" i "," M "," ρ ";" T "," T' "]" =>
  ((Pseudofunctor.StrongTrans.Modification.app (Pseudofunctor.StrongTrans.Hom.as (Iso.hom ρ)) ⟨op T⟩).toNatTrans.app
      (ULift.up (Discrete.mk (𝟙 T))) ≫
    (component M T).map (eqToIso (C := Fibre (schemeStack T') T)
      (congrArg (fun f : T ⟶ T' => ULift.up (Discrete.mk f))
        ((Category.id_comp i).trans (Category.comp_id i).symm))).hom ≫
      (Pseudofunctor.StrongTrans.naturality M (Quiver.Hom.op i).toLoc).hom.toNatTrans.app
        (ULift.up (Discrete.mk (𝟙 T'))))

/-- Two morphisms between points of a scheme are equal. -/
private theorem schemeFibre_hom_eq {V Z : Scheme.{u}} {x y : Fibre (schemeStack V) Z} (f g : x ⟶ y) :
    f = g :=
  Subsingleton.elim (α := (x.down : Discrete (Z ⟶ V)) ⟶ (y.down : Discrete (Z ⟶ V))) f g

/-- The formal part of `cellValue_restrict`: two composites which agree up to the image under a functor of
two morphisms with the same ends in a category where such morphisms are equal. -/
private theorem restrict_value_chase {𝒜 𝒲 : Type*} [Category 𝒜] [Category 𝒲]
    (hthin : ∀ {x y : 𝒜} (f g : x ⟶ y), f = g) (F : 𝒜 ⥤ 𝒲) {a₁ a₂ a₃ a₄ a₅ : 𝒜} {w₀ w₁ v₁ v₂ r₂ r₃ : 𝒲}
    {r₀ : w₀ ⟶ F.obj a₁} (κ₁ : a₁ ⟶ a₂) {n₂ : F.obj a₂ ⟶ r₂} (pb : r₃ ≅ r₂) (κ₂ : a₂ ⟶ a₃)
    {n₃ : F.obj a₃ ⟶ r₃} (h₁ : n₂ ≫ pb.inv = F.map κ₂ ≫ n₃)
    {ta : w₀ ⟶ w₁} {tn : w₁ ⟶ v₁} {R : v₁ ⟶ v₂} {Q : v₂ ⟶ r₃} {ρ' : w₁ ⟶ F.obj a₄} (κ₃ : a₄ ⟶ a₅)
    {n₅ : F.obj a₅ ⟶ v₂} (h₂ : tn ≫ R = ρ' ≫ F.map κ₃ ≫ n₅) (κ₄ : a₁ ⟶ a₄)
    (h₃ : ta ≫ ρ' = r₀ ≫ F.map κ₄) (κ₅ : a₅ ⟶ a₃) (h₄ : n₅ ≫ Q = F.map κ₅ ≫ n₃) :
    r₀ ≫ F.map κ₁ ≫ n₂ = ta ≫ tn ≫ R ≫ Q ≫ pb.hom := by
  have e : κ₁ ≫ κ₂ = κ₄ ≫ κ₃ ≫ κ₅ := hthin _ _
  have hn : n₂ = F.map κ₂ ≫ n₃ ≫ pb.hom := by
    rw [← Category.assoc, ← h₁, Category.assoc, pb.inv_hom_id, Category.comp_id]
  calc r₀ ≫ F.map κ₁ ≫ n₂ = r₀ ≫ F.map (κ₁ ≫ κ₂) ≫ n₃ ≫ pb.hom := by
        rw [hn, F.map_comp, Category.assoc]
    _ = (r₀ ≫ F.map κ₄) ≫ F.map κ₃ ≫ (F.map κ₅ ≫ n₃) ≫ pb.hom := by
        rw [e, F.map_comp, F.map_comp]; simp only [Category.assoc]
    _ = ta ≫ (ρ' ≫ F.map κ₃ ≫ n₅) ≫ Q ≫ pb.hom := by
        rw [← h₃, ← h₄]; simp only [Category.assoc]
    _ = _ := by rw [← h₂]; simp only [Category.assoc]

variable {W : StackInGroupoids.{u}} {T T' U U' : Scheme.{u}} {i : T ⟶ T'} {j : U ⟶ U'}
  {a : U ⟶ T} {b : U' ⟶ T'} (w : a ≫ i = j ≫ b)

/-- The value of a composite 2-cell at an object is the composite of the values. -/
private theorem cell_comp_app_app {X Y : StackInGroupoids.{u}} {T : Scheme.{u}}
    {f g h : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor} (α : f ⟶ g) (β : g ⟶ h) (x : Fibre X T) :
    ((α ≫ β).as.app ⟨op T⟩).toNatTrans.app x =
      (α.as.app ⟨op T⟩).toNatTrans.app x ≫ (β.as.app ⟨op T⟩).toNatTrans.app x := by
  rw [Pseudofunctor.StrongTrans.homCategory_comp_as_app]
  rfl

/-- The value of the restriction of a 2-cell along a square of morphisms, at any object. -/
theorem restrictedCell_app {A B C D W : StackInGroupoids.{u}} {V : Scheme.{u}}
    (t : B.toSchPseudofunctor ⟶ W.toSchPseudofunctor) (M : C.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
    (sa : A.toSchPseudofunctor ⟶ B.toSchPseudofunctor) (si : B.toSchPseudofunctor ⟶ C.toSchPseudofunctor)
    (sj : A.toSchPseudofunctor ⟶ D.toSchPseudofunctor) (sb : D.toSchPseudofunctor ⟶ C.toSchPseudofunctor)
    (ρ : t ≅ si ≫ M) (ew : sa ≫ si ≅ sj ≫ sb) (z : Fibre A V) :
    ((Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) sa ρ ≪≫
        (Pseudofunctor.StrongTrans.associator sa si M).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ew M ≪≫
            Pseudofunctor.StrongTrans.associator sj sb M).hom.as.app ⟨op V⟩).toNatTrans.app z =
      (ρ.hom.as.app ⟨op V⟩).toNatTrans.app ((component sa V).obj z) ≫
        (component M V).map ((ew.hom.as.app ⟨op V⟩).toNatTrans.app z) := by
  simp only [Iso.trans_hom]
  refine (cell_comp_app_app _ _ _).trans ((congrArg (_ ≫ ·) ((cell_comp_app_app _ _ _).trans
    (congrArg (_ ≫ ·) (cell_comp_app_app _ _ _)))).trans ?_)
  change (ρ.hom.as.app ⟨op V⟩).toNatTrans.app ((component sa V).obj z) ≫
    𝟙 _ ≫ (component M V).map ((ew.hom.as.app ⟨op V⟩).toNatTrans.app z) ≫ 𝟙 _ = _
  exact congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _))

/-- The value of the restriction of a 2-cell along a square is the restriction of its value. -/
theorem cellValue_restrict (t : Rep T ⟶ W.toSchPseudofunctor) (M : Rep T' ⟶ W.toSchPseudofunctor)
    (ρ : t ≅ schemeStackMap i ≫ M) (sa : Rep U ⟶ Rep T) (sb : Rep U' ⟶ Rep T')
    (ew : sa ≫ schemeStackMap i ≅ schemeStackMap j ≫ sb)
    (Γ : sa ≫ t ≅ schemeStackMap j ≫ (sb ≫ M))
    (hG : (Γ.hom.as.app ⟨op U⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 U))) =
      (ρ.hom.as.app ⟨op U⟩).toNatTrans.app ((component sa U).obj (ULift.up (Discrete.mk (𝟙 U)))) ≫
        (component M U).map ((ew.hom.as.app ⟨op U⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 U)))))
    (pa : (restrict W a).obj (TestPoint t T) ≅
      (component t U).obj ((component sa U).obj (ULift.up (Discrete.mk (𝟙 U)))))
    (ea : (component sa U).obj (ULift.up (Discrete.mk (𝟙 U))) ⟶
      (restrict (schemeStack T) a).obj (ULift.up (Discrete.mk (𝟙 T))))
    (hpa : pa.inv = (component t U).map ea ≫
      (t.naturality a.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (𝟙 T))))
    (pb : (restrict W b).obj (TestPoint M T') ≅
      (component M U').obj ((component sb U').obj (ULift.up (Discrete.mk (𝟙 U')))))
    (eb : (component sb U').obj (ULift.up (Discrete.mk (𝟙 U'))) ⟶
      (restrict (schemeStack T') b).obj (ULift.up (Discrete.mk (𝟙 T'))))
    (hpb : pb.inv = (component M U').map eb ≫
      (M.naturality b.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (𝟙 T')))) :
    CellValue[j, (sb ≫ M), Γ; U, U'] =
      pa.inv ≫ (restrict W a).map CellValue[i, M, ρ; T, T'] ≫
        (squareZeroRestrictionSquareIso W w).hom.app (TestPoint M T') ≫ (restrict W j).map pb.hom := by
  let idU : Fibre (schemeStack U) U := ULift.up (Discrete.mk (𝟙 U))
  let idU' : Fibre (schemeStack U') U' := ULift.up (Discrete.mk (𝟙 U'))
  let idT : Fibre (schemeStack T) T := ULift.up (Discrete.mk (𝟙 T))
  let idT' : Fibre (schemeStack T') T' := ULift.up (Discrete.mk (𝟙 T'))
  let ecj : (component (schemeStackMap j) U).obj idU ≅ (restrict (schemeStack U') j).obj idU' :=
    eqToIso (congrArg (fun f : U ⟶ U' => ULift.up (Discrete.mk f))
      ((Category.id_comp j).trans (Category.comp_id j).symm))
  let eci : (component (schemeStackMap i) T).obj idT ≅ (restrict (schemeStack T') i).obj idT' :=
    eqToIso (congrArg (fun f : T ⟶ T' => ULift.up (Discrete.mk f))
      ((Category.id_comp i).trans (Category.comp_id i).symm))
  let κew : (component (schemeStackMap i) U).obj ((component sa U).obj idU) ⟶
      (component sb U).obj ((component (schemeStackMap j) U).obj idU) :=
    (ew.hom.as.app ⟨op U⟩).toNatTrans.app idU
  have hΓ := hG
  have hnj : ((sb ≫ M).naturality j.op.toLoc).hom.toNatTrans.app idU' =
      (component M U).map ((sb.naturality j.op.toLoc).hom.toNatTrans.app idU') ≫
        (M.naturality j.op.toLoc).hom.toNatTrans.app ((component sb U').obj idU') := by
    change 𝟙 _ ≫ (component M U).map ((sb.naturality j.op.toLoc).hom.toNatTrans.app idU') ≫
      𝟙 _ ≫ (M.naturality j.op.toLoc).hom.toNatTrans.app ((component sb U').obj idU') ≫ 𝟙 _ = _
    simp only [Category.id_comp, Category.comp_id]
  have hna : ((schemeStackMap i ≫ M).naturality a.op.toLoc).hom.toNatTrans.app idT =
      (component M U).map (((schemeStackMap i).naturality a.op.toLoc).hom.toNatTrans.app idT) ≫
        (M.naturality a.op.toLoc).hom.toNatTrans.app ((component (schemeStackMap i) T).obj idT) := by
    change 𝟙 _ ≫ (component M U).map (((schemeStackMap i).naturality a.op.toLoc).hom.toNatTrans.app idT) ≫
      𝟙 _ ≫ (M.naturality a.op.toLoc).hom.toNatTrans.app ((component (schemeStackMap i) T).obj idT) ≫ 𝟙 _ = _
    simp only [Category.id_comp, Category.comp_id]
  have hmod := congrArg (fun φ => φ.toNatTrans.app idT) (ρ.hom.as.naturality a.op.toLoc)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at hmod
  -- the four squares of the chase
  have h₁ : (M.naturality j.op.toLoc).hom.toNatTrans.app ((component sb U').obj idU') ≫
        ((restrict W j).mapIso pb).inv =
      (component M U).map ((restrict (schemeStack T') j).map eb) ≫
        ((M.naturality j.op.toLoc).hom.toNatTrans.app ((restrict (schemeStack T') b).obj idT') ≫
          (restrict W j).map ((M.naturality b.op.toLoc).hom.toNatTrans.app idT')) := by
    have hn := (M.naturality j.op.toLoc).hom.toNatTrans.naturality eb
    refine (congrArg (_ ≫ ·) ((congrArg (restrict W j).map hpb).trans ((restrict W j).map_comp _ _))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn.symm).trans ?_)
    exact Category.assoc _ _ _
  have h₂ : (t.naturality a.op.toLoc).hom.toNatTrans.app idT ≫ (restrict W a).map
        ((ρ.hom.as.app ⟨op T⟩).toNatTrans.app idT ≫ (component M T).map eci.hom ≫
          (M.naturality i.op.toLoc).hom.toNatTrans.app idT') =
      (ρ.hom.as.app ⟨op U⟩).toNatTrans.app ((restrict (schemeStack T) a).obj idT) ≫
        (component M U).map (((schemeStackMap i).naturality a.op.toLoc).hom.toNatTrans.app idT ≫
            (restrict (schemeStack T') a).map eci.hom) ≫
          ((M.naturality a.op.toLoc).hom.toNatTrans.app ((restrict (schemeStack T') i).obj idT') ≫
            (restrict W a).map ((M.naturality i.op.toLoc).hom.toNatTrans.app idT')) := by
    have hn := (M.naturality a.op.toLoc).hom.toNatTrans.naturality eci.hom
    refine (congrArg (_ ≫ ·) (((restrict W a).map_comp _ _).trans
      (congrArg (_ ≫ ·) ((restrict W a).map_comp _ _)))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hmod.symm.trans
      (congrArg (_ ≫ ·) hna))).trans ?_)
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (congrArg (· ≫ _) ((component M U).map_comp _ _).symm))
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn.symm).trans ?_)
    exact Category.assoc _ _ _
  have h₃ := (ρ.hom.as.app ⟨op U⟩).toNatTrans.naturality ea
  have h₄ := squareZeroRestrictionSquareIso_map M w idT'
  have key := restrict_value_chase (fun f g => schemeFibre_hom_eq f g) (component M U)
    (κew ≫ (component sb U).map ecj.hom ≫
      (sb.naturality j.op.toLoc).hom.toNatTrans.app idU')
    ((restrict W j).mapIso pb) _ h₁ _ h₂ ((component (schemeStackMap i) U).map ea) h₃ _
    ((Category.assoc _ _ _).trans h₄)
  have hL : (Γ.hom.as.app ⟨op U⟩).toNatTrans.app idU ≫ (component (sb ≫ M) U).map ecj.hom ≫
        ((sb ≫ M).naturality j.op.toLoc).hom.toNatTrans.app idU' =
      (ρ.hom.as.app ⟨op U⟩).toNatTrans.app ((component sa U).obj idU) ≫
        (component M U).map (κew ≫ (component sb U).map ecj.hom ≫
          (sb.naturality j.op.toLoc).hom.toNatTrans.app idU') ≫
          (M.naturality j.op.toLoc).hom.toNatTrans.app ((component sb U').obj idU') := by
    refine (congrArg₂ (· ≫ ·) hΓ (congrArg (_ ≫ ·) hnj)).trans ?_
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (congrArg (· ≫ _) (((component M U).map_comp _ _).trans
      (congrArg (_ ≫ ·) ((component M U).map_comp _ _))).symm))
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg (_ ≫ ·) (Category.assoc _ _ _).symm
  refine hL.trans (key.trans ?_)
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (· ≫ _) hpa.symm

end HodgeAtoms.Stack
