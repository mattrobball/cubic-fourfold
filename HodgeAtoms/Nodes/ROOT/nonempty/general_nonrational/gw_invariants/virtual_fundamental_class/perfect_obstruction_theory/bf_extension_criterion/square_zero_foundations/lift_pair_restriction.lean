module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_stack_diagonal
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroFibreComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroLiftComparisonSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.lift_two_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.lift_pullback_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.lift_cell_value_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.lift_pair_cells

/-!
# Pairs of lifts and a morphism of thickenings

Let `(a, b)` be a square from `j : U ⟶ U'` to `i : T ⟶ T'`. Points of `X ×_S T'` over `T'` which restrict to given
points of `X ×_S U'` over `U'` factor the test points compatibly. For two such points the squares of the pairs
to the relative diagonals are compatible as well.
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
local notation "Pr₁" p:max h:max => TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p h

set_option hygiene false in
set_option quotPrecheck false in
local notation "Pr₂" p:max h:max => TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h

set_option hygiene false in
set_option quotPrecheck false in
/-- The value of a 2-cell at a point. -/
local notation "ValueAt[" α "," T "]" z:max =>
  Cat.Hom₂.toNatTrans (Pseudofunctor.StrongTrans.Modification.app
    (Pseudofunctor.StrongTrans.Hom.as (Iso.hom α)) ⟨op T⟩) |>.app z

set_option hygiene false in
set_option quotPrecheck false in
/-- The value of a square on the universal points is the point `P`, after a retraction. -/
local notation "HasValue[" i "," t "," P "," r ";" δ "," a "," w "," s "," θ ";" W "," T "," T' "]" =>
  ∃ m₀ : (component a T').obj (TestPoint s T') ≅ P,
    (component a T).map (squareZeroFibreComparison i δ t s θ).hom ≫
        (Pseudofunctor.StrongTrans.naturality a (Quiver.Hom.op i).toLoc).hom.toNatTrans.app (TestPoint s T') ≫
          (restrict W i).map (Iso.hom m₀) ≫ Iso.hom r =
      (ValueAt[w, T] (TestPoint t T))

set_option hygiene false in
set_option quotPrecheck false in
/-- The equation of a lift: the square `θ`, composed with the retraction, is the factorization `ρ`. -/
local notation "LiftEq[" i "," t "," M "," ρ ";" δ "," a "," w "," s "," θ "," m "]" =>
  Pseudofunctor.StrongTrans.associator t δ a ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) t w ≪≫
        Pseudofunctor.StrongTrans.rightUnitor t ≪≫ ρ =
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) θ a ≪≫
      Pseudofunctor.StrongTrans.associator (schemeStackMap i) s a ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap i) m

section Restriction

variable {X S : StackInGroupoids.{u}} {T T' U U' : Scheme.{u}} {i : T ⟶ T'} {j : U ⟶ U'}
  {a : U ⟶ T} {b : U' ⟶ T'} (w : a ≫ i = j ≫ b)
  (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor) (h' : Rep T' ⟶ S.toSchPseudofunctor)
  (hu : Rep U' ⟶ S.toSchPseudofunctor)
  (m : (twoFibreProductStack p hu).toSchPseudofunctor ⟶ (twoFibreProductStack p h').toSchPseudofunctor)
  (eFst : m ≫ (Pr₁ p h') ≅ (Pr₁ p hu))
  (B : (twoFibreProductStack p hu).toSchPseudofunctor ⟶ Rep T')
  (κ : (Pr₁ p hu) ≫ p ≅ B ≫ h') (eSnd : m ≫ (Pr₂ p h') ≅ B)
  (hm : eFst.hom ▷ p ≫ κ.hom = (α_ m (Pr₁ p h') p).hom ≫ m ◁ (twoFibreProductComm.{u, u + 1} p h').hom ≫
      (α_ m (Pr₂ p h') h').inv ≫ eSnd.hom ▷ h')
  (tj : Rep U ⟶ (twoFibreProductStack p hu).toSchPseudofunctor)
  (ti : Rep T ⟶ (twoFibreProductStack p h').toSchPseudofunctor)
  (sa : Rep U ⟶ Rep T) (sb : Rep U' ⟶ Rep T') (Θ : tj ≫ m ≅ sa ≫ ti)
  (ew : sa ≫ schemeStackMap i ≅ schemeStackMap j ≫ sb)
  (pa : (restrict (twoFibreProductStack p h') a).obj (TestPoint ti T) ≅
    (component ti U).obj ((component sa U).obj (ULift.up (Discrete.mk (𝟙 U)))))
  (ea : (component sa U).obj (ULift.up (Discrete.mk (𝟙 U))) ⟶
    (restrict (schemeStack T) a).obj (ULift.up (Discrete.mk (𝟙 T))))
  (hpa : pa.inv = (component ti U).map ea ≫
    (ti.naturality a.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (𝟙 T))))

/-- For every morphism from `T'` there is an identification of its restriction along `b` with the composite. -/
private theorem exists_pointRestriction {W : StackInGroupoids.{u}} (b : U' ⟶ T') (sb : Rep U' ⟶ Rep T')
    (M : Rep T' ⟶ W.toSchPseudofunctor)
    (e : (component sb U').obj (ULift.up (Discrete.mk (𝟙 U'))) ≅
      (restrict (schemeStack T') b).obj (ULift.up (Discrete.mk (𝟙 T')))) :
    ∃ (pb : (restrict W b).obj (TestPoint M T') ≅
        (component M U').obj ((component sb U').obj (ULift.up (Discrete.mk (𝟙 U'))))),
      pb.inv = (component M U').map e.hom ≫
        (M.naturality b.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (𝟙 T'))) :=
  ⟨((component M U').mapIso e ≪≫ (Cat.Hom.toNatIso (M.naturality b.op.toLoc)).app
    (ULift.up (Discrete.mk (𝟙 T')))).symm, rfl⟩

include hm hpa in
/-- **A lift and its restriction.** Let `Pᵢ`, `Pⱼ` be points over `T'` and `U'` with corresponding components
in `X`. The factorizations of the two test points with these values are compatible with the morphism `m`. -/
theorem exists_liftCells_of_points
    (Pi : Fibre (twoFibreProductStack p h') T') (Pj : Fibre (twoFibreProductStack p hu) U')
    (ri : (restrict (twoFibreProductStack p h') i).obj Pi ≅ TestPoint ti T)
    (rj : (restrict (twoFibreProductStack p hu) j).obj Pj ≅ TestPoint tj U)
    (μ : (component (Pr₁ p hu) U').obj Pj ≅ (restrict X b).obj ((component (Pr₁ p h') T').obj Pi))
    (d : (component B U').obj Pj ≅ (component (Pr₂ p h') U').obj ((restrict (twoFibreProductStack p h') b).obj Pi))
    (d₀ : (component sb U').obj (ULift.up (Discrete.mk (𝟙 U'))) ≅
      (restrict (schemeStack T') b).obj (ULift.up (Discrete.mk (𝟙 T'))))
    (hS : (ValueAt[κ, U'] Pj) ≫ (component h' U').map d.hom =
      (component p U').map μ.hom ≫
        (CategoricalPullback.iso (F := component p U') (G := component h' U')
          ((restrict (twoFibreProductStack p h') b).obj Pi)).hom)
    (hR : (ValueAt[eFst, U] (TestPoint tj U)) ≫ (component (Pr₁ p hu) U).map rj.inv ≫
        (restrict X j).map μ.hom =
      (component (Pr₁ p h') U).map (ValueAt[Θ, U] (ULift.up (Discrete.mk (𝟙 U)))) ≫
        (component (Pr₁ p h') U).map pa.inv ≫
          (restrict X a).map ((component (Pr₁ p h') T).map ri.inv) ≫
            (squareZeroRestrictionSquareIso X w).hom.app ((component (Pr₁ p h') T').obj Pi)) :
    ∃ (M₁ : Rep T' ⟶ (twoFibreProductStack p h').toSchPseudofunctor) (ρ₁ : ti ≅ schemeStackMap i ≫ M₁)
      (M₂ : Rep U' ⟶ (twoFibreProductStack p hu).toSchPseudofunctor) (ρ₂ : tj ≅ schemeStackMap j ≫ M₂)
      (β : M₂ ≫ m ≅ sb ≫ M₁),
      Θ ≪≫ (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) sa ρ₁ ≪≫
          (Pseudofunctor.StrongTrans.associator sa (schemeStackMap i) M₁).symm ≪≫
            Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ew M₁ ≪≫
              Pseudofunctor.StrongTrans.associator (schemeStackMap j) sb M₁) =
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ρ₂ m ≪≫
          Pseudofunctor.StrongTrans.associator (schemeStackMap j) M₂ m) ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap j) β ∧
      (∀ {D : StackInGroupoids.{u}} (δ : (twoFibreProductStack p h').toSchPseudofunctor ⟶ D.toSchPseudofunctor)
        (f : D.toSchPseudofunctor ⟶ (twoFibreProductStack p h').toSchPseudofunctor)
        (z : δ ≫ f ≅ 𝟙 (twoFibreProductStack p h').toSchPseudofunctor)
        (s : Rep T' ⟶ D.toSchPseudofunctor) (θ : ti ≫ δ ≅ schemeStackMap i ≫ s),
        HasValue[i, ti, Pi, ri; δ, f, z, s, θ; (twoFibreProductStack p h'), T, T'] →
          ∃ e : s ≫ f ≅ M₁, LiftEq[i, ti, M₁, ρ₁; δ, f, z, s, θ, e]) ∧
      (∀ {D : StackInGroupoids.{u}} (δ : (twoFibreProductStack p hu).toSchPseudofunctor ⟶ D.toSchPseudofunctor)
        (f : D.toSchPseudofunctor ⟶ (twoFibreProductStack p hu).toSchPseudofunctor)
        (z : δ ≫ f ≅ 𝟙 (twoFibreProductStack p hu).toSchPseudofunctor)
        (s : Rep U' ⟶ D.toSchPseudofunctor) (θ : tj ≫ δ ≅ schemeStackMap j ≫ s),
        HasValue[j, tj, Pj, rj; δ, f, z, s, θ; (twoFibreProductStack p hu), U, U'] →
          ∃ e : s ≫ f ≅ M₂, LiftEq[j, tj, M₂, ρ₂; δ, f, z, s, θ, e]) := by
  obtain ⟨l, hl⟩ := exists_pulledPoint_iso p h' hu m eFst B κ eSnd hm Pj Pi μ d hS
  have K := pulledPoint_iso_restrict w p h' hu m eFst tj ti (sa ≫ ti) Θ Pj Pi μ _ _ rj ri pa hR l hl
  obtain ⟨M₁, ρ₁, e₁, h₁, H₁⟩ := exists_liftCell_point i ti Pi ri
  obtain ⟨M₂, ρ₂, e₂, h₂, H₂⟩ := exists_liftCell_point j tj Pj rj
  obtain ⟨pb, hpb⟩ := exists_pointRestriction b sb M₁ d₀
  obtain ⟨β, hβ⟩ := exists_liftCell_comp i j a b m tj ti (sa ≫ ti) Θ M₂ ρ₂ Pj rj e₂ h₂
    M₁ ρ₁ Pi ri e₁ h₁ (squareZeroRestrictionSquareIso (twoFibreProductStack p h') w) pa
    (sb ≫ M₁) pb _ (cellValue_restrict w ti M₁ ρ₁ sa sb ew _ (restrictedCell_app ti M₁ _ _ _ _ ρ₁ ew _) pa ea hpa pb _ hpb) l K
  exact ⟨M₁, ρ₁, M₂, ρ₂, β, hβ, fun δ f z s θ ⟨m₀, h⟩ => H₁ δ f z s θ m₀ h,
    fun δ f z s θ ⟨m₀, h⟩ => H₂ δ f z s θ m₀ h⟩

end Restriction

end HodgeAtoms.Stack
