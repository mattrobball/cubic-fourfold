module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.comm_eq_of_square_eq.api

public section
namespace HodgeAtoms.Stack
open CategoryTheory Bicategory Limits Opposite
open scoped Pseudofunctor.StrongTrans

theorem projection_cell_conjugate {M B : Type*} [Category* M] [Category* B]
    (p q : M ⥤ B) {x y s t : M} (e : x ≅ s) (d : y ≅ t)
    (u : p.obj x ⟶ q.obj x) (v : p.obj y ⟶ q.obj y) (a : s ⟶ t) :
    p.map a ≫ (p.map d.inv ≫ v ≫ q.map d.hom) =
      (p.map e.inv ≫ u ≫ q.map e.hom) ≫ q.map a ↔
    p.map (e.hom ≫ a ≫ d.inv) ≫ v = u ≫ q.map (e.hom ≫ a ≫ d.inv) := by
  rw [← cancel_epi (p.map e.hom), ← cancel_mono (q.map d.inv)]
  simp only [Category.assoc, ← Functor.map_comp_assoc, ← Functor.map_comp, Iso.hom_inv_id]
  erw [q.map_id, p.map_id, Category.comp_id, Category.id_comp]

variable {D : Type*} [Category* D] {U M S Y B : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{0,1}}
  {π : U ⟶ M} {g : S ⟶ M} {k : Y ⟶ U} {f : Y ⟶ S}

theorem square_lift_obj (sq : TwoCartesianSquareAt π g k f)
    (T : LocallyDiscrete Dᵒᵖ) (x : U.obj T) (t : S.obj T)
    (e : (π.app T).toFunctor.obj x ≅ (g.app T).toFunctor.obj t) :
    ∃ (z : Y.obj T) (i : (k.app T).toFunctor.obj z ≅ x)
      (j : (f.app T).toFunctor.obj z ≅ t),
      (π.app T).toFunctor.map i.hom ≫ e.hom =
        (sq.comm.hom.as.app T).toNatTrans.app z ≫ (g.app T).toFunctor.map j.hom := by
  have h := sq.comm_heq
  have ha := sq.apex_eq
  have hk := sq.fst_heq
  have hf := sq.snd_heq
  generalize sq.comm = w at h ⊢
  generalize sq.square = Q at ha hk hf h
  clear sq
  subst ha
  cases eq_of_heq hk
  cases eq_of_heq hf
  rw [eq_of_heq h]
  let c : CategoricalPullback (π.app T).toFunctor (g.app T).toFunctor := ⟨x,t,e⟩
  have hq := Q.isEquivalence T.as
  obtain ⟨z, ⟨a⟩⟩ := hq.essSurj.mem_essImage c
  refine ⟨z, (CategoricalPullback.π₁ _ _).mapIso a, (CategoricalPullback.π₂ _ _).mapIso a, ?_⟩
  rw [← Pseudofunctor.StrongTrans.isoApp_hom]
  exact a.hom.w

theorem projection_cell_transfer (w : k ≫ π ≅ f ≫ g) (p q : M ⟶ B) (δ : π ≫ p ≅ π ≫ q) :
    ∃ c : f ≫ (g ≫ p) ≅ f ≫ (g ≫ q), ∀ (T : LocallyDiscrete Dᵒᵖ) (x y : Y.obj T)
      (a : (f.app T).toFunctor.obj x ⟶ (f.app T).toFunctor.obj y),
      let r := (w.hom.as.app T).toNatTrans.app x ≫ (g.app T).toFunctor.map a ≫
        (w.inv.as.app T).toNatTrans.app y
      ((g ≫ p).app T).toFunctor.map a ≫ (c.hom.as.app T).toNatTrans.app y =
        (c.hom.as.app T).toNatTrans.app x ≫ ((g ≫ q).app T).toFunctor.map a ↔
      (p.app T).toFunctor.map r ≫ (δ.hom.as.app T).toNatTrans.app ((k.app T).toFunctor.obj y) =
        (δ.hom.as.app T).toNatTrans.app ((k.app T).toFunctor.obj x) ≫ (q.app T).toFunctor.map r := by
  let c := (α_ f g p).symm ≪≫ whiskerRightIso w.symm p ≪≫ (α_ k π p) ≪≫
    whiskerLeftIso k δ ≪≫ (α_ k π q).symm ≪≫ whiskerRightIso w q ≪≫ (α_ f g q)
  refine ⟨c, fun T x y a => ?_⟩
  let j : (k ≫ π).app T ≅ (f ≫ g).app T :=
    ⟨w.hom.as.app T, w.inv.as.app T, congrArg (fun m => m.as.app T) w.hom_inv_id,
      congrArg (fun m => m.as.app T) w.inv_hom_id⟩
  let i := Cat.Hom.toNatIso j
  have hc (z : Y.obj T) : (c.hom.as.app T).toNatTrans.app z =
      (p.app T).toFunctor.map (i.app z).inv ≫
      (δ.hom.as.app T).toNatTrans.app ((k.app T).toFunctor.obj z) ≫
      (q.app T).toFunctor.map (i.app z).hom := by
    change 𝟙 _ ≫ (p.app T).toFunctor.map (i.app z).inv ≫ 𝟙 _ ≫
      (δ.hom.as.app T).toNatTrans.app ((k.app T).toFunctor.obj z) ≫ 𝟙 _ ≫
      (q.app T).toFunctor.map (i.app z).hom ≫ 𝟙 _ = _
    simp only [Category.id_comp]
    erw [Category.comp_id]
  dsimp only
  rw [hc, hc]
  exact projection_cell_conjugate (p.app T).toFunctor (q.app T).toFunctor (i.app x) (i.app y)
    ((δ.hom.as.app T).toNatTrans.app ((k.app T).toFunctor.obj x))
    ((δ.hom.as.app T).toNatTrans.app ((k.app T).toFunctor.obj y)) ((g.app T).toFunctor.map a)

end HodgeAtoms.Stack
