module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardDerivedSlice
open TauCeti.SheafOfModules (ringCatSheaf)
public noncomputable section
open CategoryTheory
namespace HodgeAtoms.Stack.CotangentLocal

variable {C : Type 1} [SmallCategory C] (J : GrothendieckTopology C)
    {U V : C} (j : V ⟶ U)
set_option quotPrecheck false in
local notation "pull" => J.overMapPullback AddCommGrpCat.{1} j
variable (O : Sheaf J CommRingCat.{1})
    [J.HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    [(J.over V).HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]

set_option quotPrecheck false in
local notation "ModAt(" q ")" => SheafOfModules.{1} (ringCatSheaf (O.over q))
set_option quotPrecheck false in
local notation "W(" q ")" => SheafOfModules.toSheaf.{1} (ringCatSheaf (O.over q))
set_option quotPrecheck false in
local notation "B(" q "," d ")" => (SheafOfModules.overFunctor.{1} (ringCatSheaf O) q).mapArrow.obj d

/-- Restriction along two nested slices agrees with direct restriction, both on module arrows and after forgetting to abelian sheaves. -/
theorem moduleRoof_target
    (d : Arrow (SheafOfModules.{1} (ringCatSheaf O))) :
    let t := (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d
    let F : ModAt(U) ⥤ ModAt(V) := SheafOfModules.overMap.{1} (ringCatSheaf O) j
    let L := W(U) ⋙ (pull)
    let R := W(V) ⋙ 𝟭 (Sheaf (J.over V) AddCommGrpCat.{1})
    B(V,d) = F.mapArrow.obj B(U,d) ∧ L = F ⋙ R ∧
    (pull).mapArrow.obj ((J.overPullback AddCommGrpCat.{1} U).mapArrow.obj t) =
      L.mapArrow.obj B(U,d) ∧
    (J.overPullback AddCommGrpCat.{1} V).mapArrow.obj t = R.mapArrow.obj B(V,d) := by
  intro t F L R
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  · rfl

end HodgeAtoms.Stack.CotangentLocal
