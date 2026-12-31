module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroFibreComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroLiftComparisonSquare

/-!
# The points of a lift and of its restriction

A lift `x` of a square over `T ⟶ T'` gives a point of `X ×_S T'` over `T'`. The restriction of `x` along a square
from `U ⟶ U'` gives a point of `X ×_S U'` over `U'`. The two points satisfy the hypotheses of
`exists_liftCells_of_points`.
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


/-- The value of a composite 2-cell at an object is the composite of the values. -/
private theorem point_comp_app_app {X Y : StackInGroupoids.{u}} {T : Scheme.{u}}
    {f g h : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor} (α : f ⟶ g) (β : g ⟶ h) (x : Fibre X T) :
    ((α ≫ β).as.app ⟨op T⟩).toNatTrans.app x =
      (α.as.app ⟨op T⟩).toNatTrans.app x ≫ (β.as.app ⟨op T⟩).toNatTrans.app x := by
  rw [Pseudofunctor.StrongTrans.homCategory_comp_as_app]
  rfl

/-- The value of the first projection cell of the comparison of the two test points. -/
theorem firstProjectionCell_app {A C Y Z X : StackInGroupoids.{u}} {V : Scheme.{u}}
    (tj : A.toSchPseudofunctor ⟶ Z.toSchPseudofunctor) (m : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (sa : A.toSchPseudofunctor ⟶ C.toSchPseudofunctor) (ti : C.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (f : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (f' : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (g : C.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (Θ : tj ≫ m ≅ sa ≫ ti) (eFst : m ≫ f ≅ f') (αi : ti ≫ f ≅ g) (αj : tj ≫ f' ≅ sa ≫ g)
    (hΘ : Θ.hom ▷ f = ((α_ tj m f) ≪≫ Bicategory.whiskerLeftIso tj eFst ≪≫ αj ≪≫
      ((α_ sa ti f) ≪≫ Bicategory.whiskerLeftIso sa αi).symm).hom) (z : Fibre A V) :
    (component f V).map (ValueAt[Θ, V] z) ≫ (ValueAt[αi, V] ((component sa V).obj z)) =
      (ValueAt[eFst, V] ((component tj V).obj z)) ≫ (ValueAt[αj, V] z) := by
  have h : Θ.hom ▷ f ≫ (α_ sa ti f).hom ≫ sa ◁ αi.hom = (α_ tj m f).hom ≫ tj ◁ eFst.hom ≫ αj.hom := by
    rw [hΘ]
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerLeftIso_inv, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id, Category.comp_id]
  have h' := congrArg (fun k => (k.as.app ⟨op V⟩).toNatTrans.app z) h
  refine Eq.trans ?_ (h'.trans ?_)
  · refine Eq.symm ((point_comp_app_app _ _ _).trans ((congrArg (_ ≫ ·) (point_comp_app_app _ _ _)).trans ?_))
    change (component f V).map (ValueAt[Θ, V] z) ≫ 𝟙 _ ≫ (ValueAt[αi, V] ((component sa V).obj z)) = _
    exact congrArg (_ ≫ ·) (Category.id_comp _)
  · refine (point_comp_app_app _ _ _).trans ((congrArg (_ ≫ ·) (point_comp_app_app _ _ _)).trans ?_)
    change 𝟙 _ ≫ (ValueAt[eFst, V] ((component tj V).obj z)) ≫ (ValueAt[αj, V] z) = _
    exact Category.id_comp _

/-- The formal part of `restrictedPoint_fst`. -/
private theorem restrictedPoint_chase {𝒞 : Type*} [Category 𝒞]
    {e₀ e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ : 𝒞} {eF : e₀ ⟶ e₁} {aj : e₁ ⟶ e₂} {rj : e₁ ⟶ e₃} {μ : e₃ ⟶ e₄}
    {Θ : e₀ ⟶ e₅} {ai : e₅ ≅ e₂} {pa : e₅ ⟶ e₆} {ri : e₆ ⟶ e₇} {Q : e₇ ⟶ e₄}
    {pg : e₂ ⟶ e₈} {xi : e₇ ⟶ e₈} [IsIso xi] {at' : e₆ ⟶ e₈} {xj : e₃ ⟶ e₂} [IsIso xj]
    (h₁ : Θ ≫ ai.hom = eF ≫ aj) (h₂ : rj ≫ xj = aj) (h₃ : ri ≫ xi = at') (h₄ : pa ≫ at' = ai.hom ≫ pg)
    (h₅ : xj ≫ pg ≫ inv xi ≫ Q = μ) :
    eF ≫ rj ≫ μ = Θ ≫ pa ≫ ri ≫ Q := by
  have hri : ri = at' ≫ inv xi := by rw [← h₃, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  calc eF ≫ rj ≫ μ = eF ≫ (rj ≫ xj) ≫ pg ≫ inv xi ≫ Q := by rw [← h₅]; simp only [Category.assoc]
    _ = (Θ ≫ ai.hom) ≫ pg ≫ inv xi ≫ Q := by rw [h₂, h₁]; simp only [Category.assoc]
    _ = Θ ≫ (pa ≫ at') ≫ inv xi ≫ Q := by rw [h₄]; simp only [Category.assoc]
    _ = _ := by rw [hri]; simp only [Category.assoc]

section Points

variable {X S : StackInGroupoids.{u}} {T T' U U' : Scheme.{u}} {i : T ⟶ T'} {j : U ⟶ U'}
  {a : U ⟶ T} {b : U' ⟶ T'} (w : a ≫ i = j ≫ b)
  (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor) (h' : Rep T' ⟶ S.toSchPseudofunctor)
  (sa : Rep U ⟶ Rep T) (sb : Rep U' ⟶ Rep T')
  (g : Rep T ⟶ X.toSchPseudofunctor)

set_option backward.isDefEq.respectTransparency false in
/-- The condition over `U'` on the point of the restriction of a lift. -/
theorem restrictedPoint_snd (Fi : Fibre X T') (φ : (component p T').obj Fi ≅ TestPoint h' T')
    (Fj : Fibre X U') (φ' : (component p U').obj Fj ≅ TestPoint (sb ≫ h') U')
    (μ : Fj ≅ (restrict X b).obj Fi)
    (eb : (component sb U').obj (ULift.up (Discrete.mk (𝟙 U'))) ≅
      (restrict (schemeStack T') b).obj (ULift.up (Discrete.mk (𝟙 T'))))
    (hφ : φ'.hom ≫ (component h' U').map eb.hom ≫
        (h'.naturality b.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (𝟙 T'))) =
      (component p U').map μ.hom ≫ (p.naturality b.op.toLoc).hom.toNatTrans.app Fi ≫
        (restrict S b).map φ.hom) :
    let Pi : Fibre (twoFibreProductStack p h') T' :=
      (⟨Fi, ULift.up (Discrete.mk (𝟙 T')), φ⟩ : CategoricalPullback (component p T') (component h' T'))
    let Pj : Fibre (twoFibreProductStack p (sb ≫ h')) U' :=
      (⟨Fj, ULift.up (Discrete.mk (𝟙 U')), φ'⟩ : CategoricalPullback (component p U') (component (sb ≫ h') U'))
    (ValueAt[(twoFibreProductComm.{u, u + 1} p (sb ≫ h') ≪≫
        (α_ (Pr₂ p (sb ≫ h')) sb h').symm), U'] Pj) ≫ (component h' U').map eb.hom =
      (component p U').map μ.hom ≫
        (CategoricalPullback.iso (F := component p U') (G := component h' U')
          ((restrict (twoFibreProductStack p h') b).obj Pi)).hom := by
  intro Pi Pj
  let idT' : Fibre (schemeStack T') T' := ULift.up (Discrete.mk (𝟙 T'))
  let nb := (Cat.Hom.toNatIso (h'.naturality b.op.toLoc)).app idT'
  have hκ : (ValueAt[(twoFibreProductComm.{u, u + 1} p (sb ≫ h') ≪≫
        (α_ (Pr₂ p (sb ≫ h')) sb h').symm), U'] Pj) = φ'.hom := by
    refine (point_comp_app_app (X := twoFibreProductStack p (sb ≫ h')) (Y := S)
      (twoFibreProductComm.{u, u + 1} p (sb ≫ h')).hom ((α_ (Pr₂ p (sb ≫ h')) sb h').symm).hom Pj).trans ?_
    change φ'.hom ≫ 𝟙 _ = φ'.hom
    exact Category.comp_id _
  have hiso : (CategoricalPullback.iso (F := component p U') (G := component h' U')
      ((restrict (twoFibreProductStack p h') b).obj Pi)).hom =
        (p.naturality b.op.toLoc).hom.toNatTrans.app Fi ≫ (restrict S b).map φ.hom ≫ nb.inv := by
    rfl
  have hφ' : φ'.hom ≫ (component h' U').map eb.hom ≫ nb.hom =
      (component p U').map μ.hom ≫ (p.naturality b.op.toLoc).hom.toNatTrans.app Fi ≫
        (restrict S b).map φ.hom := hφ
  refine (congrArg (· ≫ (component h' U').map eb.hom) hκ).trans ?_
  refine Eq.trans ?_ (congrArg ((component p U').map μ.hom ≫ ·) hiso).symm
  refine (cancel_mono nb.hom).mp ?_
  refine (Category.assoc _ _ _).trans (hφ'.trans ?_)
  refine Eq.symm ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ?_)))))
  exact (congrArg (_ ≫ ·) nb.inv_hom_id).trans (Category.comp_id _)

set_option backward.isDefEq.respectTransparency false in
/-- The condition over `U` on the point of the restriction of a lift. -/
theorem restrictedPoint_fst (hu : Rep U' ⟶ S.toSchPseudofunctor)
    (m : (twoFibreProductStack p hu).toSchPseudofunctor ⟶ (twoFibreProductStack p h').toSchPseudofunctor)
    (eFst : m ≫ (Pr₁ p h') ≅ (Pr₁ p hu))
    (tj : Rep U ⟶ (twoFibreProductStack p hu).toSchPseudofunctor)
    (ti : Rep T ⟶ (twoFibreProductStack p h').toSchPseudofunctor) (Θ : tj ≫ m ≅ sa ≫ ti)
    (αi : ti ≫ (Pr₁ p h') ≅ g) (αj : tj ≫ (Pr₁ p hu) ≅ sa ≫ g)
    (hΘ : Θ.hom ▷ (Pr₁ p h') = ((α_ tj m (Pr₁ p h')) ≪≫ Bicategory.whiskerLeftIso tj eFst ≪≫ αj ≪≫
      ((α_ sa ti (Pr₁ p h')) ≪≫ Bicategory.whiskerLeftIso sa αi).symm).hom)
    (Pi : Fibre (twoFibreProductStack p h') T') (Pj : Fibre (twoFibreProductStack p hu) U')
    (ri : (restrict (twoFibreProductStack p h') i).obj Pi ≅ TestPoint ti T)
    (rj : (restrict (twoFibreProductStack p hu) j).obj Pj ≅ TestPoint tj U)
    (xi : (restrict X i).obj ((component (Pr₁ p h') T').obj Pi) ≅ TestPoint g T)
    (hi : (component (Pr₁ p h') T).map ri.hom ≫ (ValueAt[αi, T] (ULift.up (Discrete.mk (𝟙 T)))) = xi.hom)
    (xj : (restrict X j).obj ((component (Pr₁ p hu) U').obj Pj) ≅ TestPoint (sa ≫ g) U)
    (hj : (component (Pr₁ p hu) U).map rj.hom ≫ (ValueAt[αj, U] (ULift.up (Discrete.mk (𝟙 U)))) = xj.hom)
    (μ : (component (Pr₁ p hu) U').obj Pj ≅ (restrict X b).obj ((component (Pr₁ p h') T').obj Pi))
    (pa : (restrict (twoFibreProductStack p h') a).obj (TestPoint ti T) ≅
      (component ti U).obj ((component sa U).obj (ULift.up (Discrete.mk (𝟙 U)))))
    (ea : (component sa U).obj (ULift.up (Discrete.mk (𝟙 U))) ⟶
      (restrict (schemeStack T) a).obj (ULift.up (Discrete.mk (𝟙 T))))
    (hpa : pa.inv = (component ti U).map ea ≫
      (ti.naturality a.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (𝟙 T))))
    (hx : xj.hom ≫ ((component g U).map ea ≫
        (g.naturality a.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (𝟙 T)))) ≫
          (restrict X a).map xi.inv ≫ (squareZeroRestrictionSquareIso X w).hom.app ((component (Pr₁ p h') T').obj Pi) =
      (restrict X j).map μ.hom) :
    (ValueAt[eFst, U] (TestPoint tj U)) ≫ (component (Pr₁ p hu) U).map rj.inv ≫ (restrict X j).map μ.hom =
      (component (Pr₁ p h') U).map (ValueAt[Θ, U] (ULift.up (Discrete.mk (𝟙 U)))) ≫
        (component (Pr₁ p h') U).map pa.inv ≫
          (restrict X a).map ((component (Pr₁ p h') T).map ri.inv) ≫
            (squareZeroRestrictionSquareIso X w).hom.app ((component (Pr₁ p h') T').obj Pi) := by
  let idU : Fibre (schemeStack U) U := ULift.up (Discrete.mk (𝟙 U))
  let idT : Fibre (schemeStack T) T := ULift.up (Discrete.mk (𝟙 T))
  let ai := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αi ⟨op U⟩)).app ((component sa U).obj idU)
  have hai : ai.hom = ValueAt[αi, U] ((component sa U).obj idU) :=
    congrArg (fun t => t.toNatTrans.app ((component sa U).obj idU))
      (Pseudofunctor.StrongTrans.isoApp_hom αi ⟨op U⟩)
  have h₁ := firstProjectionCell_app tj m sa ti (Pr₁ p h') (Pr₁ p hu) g Θ eFst αi αj hΘ idU
  have hmod := congrArg (fun φ => φ.toNatTrans.app idT) (αi.hom.as.naturality a.op.toLoc)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at hmod
  have hnat := (αi.hom.as.app ⟨op U⟩).toNatTrans.naturality ea
  have hn : ((ti ≫ (Pr₁ p h')).naturality a.op.toLoc).hom.toNatTrans.app idT =
      (component (Pr₁ p h') U).map ((ti.naturality a.op.toLoc).hom.toNatTrans.app idT) := by
    change 𝟙 _ ≫ (component (Pr₁ p h') U).map ((ti.naturality a.op.toLoc).hom.toNatTrans.app idT) ≫ 𝟙 _ ≫
      𝟙 _ ≫ 𝟙 _ = _
    simp only [Category.id_comp, Category.comp_id]
  have hrj : (component (Pr₁ p hu) U).map rj.inv ≫ xj.hom = ValueAt[αj, U] idU := by
    rw [← hj, ← Category.assoc]
    refine (congrArg (· ≫ _) (((component (Pr₁ p hu) U).mapIso rj).inv_hom_id)).trans (Category.id_comp _)
  have hri : (restrict X a).map ((component (Pr₁ p h') T).map ri.inv) ≫ (restrict X a).map xi.hom =
      (restrict X a).map (ValueAt[αi, T] idT) := by
    refine ((restrict X a).map_comp _ _).symm.trans (congrArg (restrict X a).map ?_)
    rw [← hi, ← Category.assoc]
    refine (congrArg (· ≫ _) (((component (Pr₁ p h') T).mapIso ri).inv_hom_id)).trans (Category.id_comp _)
  have h₄ : (component (Pr₁ p h') U).map pa.inv ≫ (restrict X a).map (ValueAt[αi, T] idT) =
      ai.hom ≫ (component g U).map ea ≫ (g.naturality a.op.toLoc).hom.toNatTrans.app idT := by
    rw [hai, hpa]
    refine (congrArg (· ≫ _) ((component (Pr₁ p h') U).map_comp _ _)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) ((congrArg (· ≫ _) hn.symm).trans hmod.symm)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hnat).trans ?_)
    exact Category.assoc _ _ _
  refine restrictedPoint_chase (ai := ai) (xi := (restrict X a).map xi.hom) (xj := xj.hom)
    ((congrArg (_ ≫ ·) hai).trans h₁) hrj hri h₄ ?_
  refine Eq.trans (congrArg (xj.hom ≫ ·) (congrArg (_ ≫ ·) (congrArg (· ≫ _) ?_))) hx
  rw [← Functor.map_inv, IsIso.Iso.inv_hom]

end Points

end HodgeAtoms.Stack
