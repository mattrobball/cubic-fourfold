module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.unit_point
public section
open CategoryTheory CategoryTheory.Sheaf Opposite HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonoidalCategory
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- A comparison of sections in two frames computes the induced endomorphism of the unit. -/
theorem bigJFixed_point_frame {C D : Type 1} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify J AddCommGrpCat.{1}] [HasWeakSheafify K AddCommGrpCat.{1}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{1}] [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
    {R : Sheaf J CommRingCat.{1}} {S : Sheaf K CommRingCat.{1}}
    (g : RingedToposMorphism R S) {V : C} {U : D}
    (p : (g.geometric.L.obj ((presheafToSheaf J (Type 1)).obj
      (yoneda.obj V))).obj.obj (op U))
    {M : SheafOfModules.{1} (ringCatSheaf R)} {N : SheafOfModules.{1} (ringCatSheaf S)}
    (e : 𝟙_ _ ≅ M) (e' : 𝟙_ _ ≅ N) (c : (modulePullback R S g).obj M ⟶ N)
    (a : S.obj.obj (op U))
    (hc : c.val.app (op U) (modulePullbackPointValue g M p
        (e.hom.val.app (op V) (1 : R.obj.obj (op V)))) =
      (show (ringCatSheaf S).obj.obj (op U) from a) •
        e'.hom.val.app (op U) (1 : S.obj.obj (op U))) :
    letI := modulePullbackMonoidal R S g
    ∃ d : 𝟙_ (SheafOfModules.{1} (ringCatSheaf S)) ⟶ 𝟙_ _,
      (Functor.Monoidal.εIso (modulePullback R S g)).hom ≫ (modulePullback R S g).map e.hom ≫ c =
        d ≫ e'.hom ∧ d.val.app (op U) (1 : S.obj.obj (op U)) = a := by
  let := modulePullbackMonoidal R S g
  let F := modulePullback R S g
  let z := (Functor.Monoidal.εIso F).hom
  let m := z ≫ F.map e.hom ≫ c
  refine ⟨m ≫ e'.inv, ?_, ?_⟩
  · rw [Category.assoc, e'.inv_hom_id, Category.comp_id]
  · let one : S.obj.obj (op U) := 1
    have h : m.val.app (op U) one =
        (show (ringCatSheaf S).obj.obj (op U) from a) • e'.hom.val.app (op U) one := by
      change c.val.app (op U) (((F.map e.hom).val.app (op U)).hom (z.val.app (op U) one)) = _
      refine (congrArg (fun x => c.val.app (op U) (((F.map e.hom).val.app (op U)).hom x))
        (bigJFixed_unit_point g p)).trans ?_
      exact (congrArg (c.val.app (op U))
        (modulePullbackPointValue_naturality g e.hom p (1 : R.obj.obj (op V)))).trans hc
    refine (congrArg (e'.inv.val.app (op U)) h).trans ?_
    rw [map_smul]
    change _ • (e'.hom ≫ e'.inv).val.app (op U) one = _
    rw [e'.hom_inv_id]
    exact mul_one a

/-- Pullback of a scalar endomorphism in the monoidal unit frame evaluates by the structure map. -/
theorem bigJFixed_unit_value {C D : Type 1} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify J AddCommGrpCat.{1}] [HasWeakSheafify K AddCommGrpCat.{1}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{1}] [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
    {R : Sheaf J CommRingCat.{1}} {S : Sheaf K CommRingCat.{1}}
    (g : RingedToposMorphism R S) {V : C} {U : D}
    (p : (g.geometric.L.obj ((presheafToSheaf J (Type 1)).obj
      (yoneda.obj V))).obj.obj (op U))
    (d : 𝟙_ (SheafOfModules.{1} (ringCatSheaf R)) ⟶ 𝟙_ _) :
    letI := modulePullbackMonoidal R S g
    let e := Functor.Monoidal.εIso (modulePullback R S g)
    (e.hom ≫ (modulePullback R S g).map d ≫ e.inv).val.app (op U) (1 : S.obj.obj (op U)) =
      cotangentPulledBackRingSections g.geometric g.structureMap p
        (d.val.app (op V) (1 : R.obj.obj (op V))) := by
  let := modulePullbackMonoidal R S g
  let F := modulePullback R S g
  let e := Functor.Monoidal.εIso F
  let x : R.obj.obj (op V) := 1
  let y : S.obj.obj (op U) := 1
  let a : (ringCatSheaf R).obj.obj (op V) := d.val.app (op V) x
  have ha : d.val.app (op V) x = a • (show (𝟙_ (SheafOfModules.{1} (ringCatSheaf R))).val.obj (op V) from x) :=
    (mul_one (show R.obj.obj (op V) from a)).symm
  refine (congrArg (fun z => e.inv.val.app (op U) (((F.map d).val.app (op U)).hom z))
    (bigJFixed_unit_point g p)).trans ?_
  refine (congrArg (e.inv.val.app (op U)) (modulePullbackPointValue_naturality g d p x)).trans ?_
  have hz := (congrArg (modulePullbackPointValue g (𝟙_ _) p) ha).trans
    ((modulePullbackPointValue_linear g (𝟙_ _) p).2 a x)
  refine (congrArg (e.inv.val.app (op U)) hz).trans ?_
  rw [map_smul, ← bigJFixed_unit_point g p]
  change _ • (e.hom ≫ e.inv).val.app (op U) y = _
  rw [e.hom_inv_id]
  exact mul_one (cotangentPulledBackRingSections g.geometric g.structureMap p a)
end HodgeAtoms
