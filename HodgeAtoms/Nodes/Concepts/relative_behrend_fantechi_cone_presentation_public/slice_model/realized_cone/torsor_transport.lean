module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.QuotientIso
import Mathlib.CategoryTheory.Sites.CoverLifting

/-!
# Pulling back an object of a quotient `[B/A]` along a functor of sites

Let `F` be a continuous and cocontinuous functor of sites, and let the abelian sheaves `A` and `A'`
of the two sites have the same sections along `F`. An `A'`-torsor with an equivariant map to `B'`
pulls back along `F` to an `A`-torsor with an equivariant map to `B`. The sheaves may take values in
different universes: the sections of a torsor are empty or a copy of the sections of the group.
-/

public section

universe w w' v u v' u'

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {D : Type u} [Category.{v} D] {K : GrothendieckTopology D}
  {A B : Sheaf K AddCommGrpCat.{w}} {d : A ⟶ B}
  {D' : Type u'} [Category.{v'} D'] {K' : GrothendieckTopology D'}
  {A' B' : Sheaf K' AddCommGrpCat.{w'}} {d' : A' ⟶ B'}

/-- The sections of a torsor are as small as the sections of its group. -/
theorem small_torsor_sections (P : QuotientObject K' A' B' d') (W : D')
    [Small.{w} (A'.obj.obj (op W))] : Small.{w} (P.torsor.sheaf.obj.obj (op W)) := by
  rcases isEmpty_or_nonempty (P.torsor.sheaf.obj.obj (op W)) with h | ⟨⟨p⟩⟩
  · infer_instance
  · refine small_of_surjective (f := fun a : A'.obj.obj (op W) =>
      abelianSheafToGrpSheafObjEquiv A' (op W) (Multiplicative.ofAdd a) • p) fun q => ?_
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf K').obj A').obj.obj (op W)) p q
    obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv A' (op W)).surjective g
    exact ⟨a.toAdd, hg⟩

/-- An object of `[B'/A']` pulls back along a continuous and cocontinuous functor `F` of sites to an
object of `[B/A]`, if `A` and `B` have the sections of `A'` and `B'` along `F`. -/
theorem exists_quotientObject_pullback (F : D ⥤ D') [F.IsContinuous K K'] [F.IsCocontinuous K K']
    (a : ∀ W : D, A'.obj.obj (op (F.obj W)) ≃+ A.obj.obj (op W))
    (ha : ∀ {W W' : D} (f : W ⟶ W') (x : A'.obj.obj (op (F.obj W'))),
      a W (A'.obj.map (F.map f).op x) = A.obj.map f.op (a W' x))
    (b : ∀ W : D, B'.obj.obj (op (F.obj W)) →+ B.obj.obj (op W))
    (hb : ∀ {W W' : D} (f : W ⟶ W') (x : B'.obj.obj (op (F.obj W'))),
      b W (B'.obj.map (F.map f).op x) = B.obj.map f.op (b W' x))
    (hd : ∀ (W : D) (x : A'.obj.obj (op (F.obj W))),
      b W (d'.hom.app (op (F.obj W)) x) = d.hom.app (op W) (a W x))
    (P : QuotientObject K' A' B' d') :
    ∃ (Q : QuotientObject K A B d) (θ : ∀ W : D, Q.torsor.sheaf.obj.obj (op W) ≃
        P.torsor.sheaf.obj.obj (op (F.obj W))),
      (∀ {W W' : D} (f : W ⟶ W') (q : Q.torsor.sheaf.obj.obj (op W')),
        θ W (Q.torsor.sheaf.obj.map f.op q) = P.torsor.sheaf.obj.map (F.map f).op (θ W' q)) ∧
      (∀ (W : D) (x : A'.obj.obj (op (F.obj W))) (q : Q.torsor.sheaf.obj.obj (op W)),
        θ W (abelianSheafToGrpSheafObjEquiv A (op W) (Multiplicative.ofAdd (a W x)) • q) =
          abelianSheafToGrpSheafObjEquiv A' (op (F.obj W)) (Multiplicative.ofAdd x) • θ W q) ∧
      ∀ (W : D) (q : Q.torsor.sheaf.obj.obj (op W)), Q.toB W q = b W (P.toB (F.obj W) (θ W q)) := by
  have hA (W : D) : Small.{w} (A'.obj.obj (op (F.obj W))) := ⟨_, ⟨(a W).toEquiv⟩⟩
  have hP (W : D) : Small.{w} (P.torsor.sheaf.obj.obj (op (F.obj W))) :=
    small_torsor_sections P (F.obj W)
  let θ (W : D) : Shrink.{w} (P.torsor.sheaf.obj.obj (op (F.obj W))) ≃
      P.torsor.sheaf.obj.obj (op (F.obj W)) := (equivShrink _).symm
  let S : Dᵒᵖ ⥤ Type w :=
    { obj := fun W => Shrink.{w} (P.torsor.sheaf.obj.obj (op (F.obj W.unop)))
      map := fun {W W'} f => TypeCat.ofHom fun q =>
        (θ W'.unop).symm (P.torsor.sheaf.obj.map (F.map f.unop).op (θ W.unop q))
      map_id := fun W => ConcreteCategory.hom_ext _ _ fun q => by
        refine (congrArg (θ W.unop).symm ?_).trans ((θ W.unop).symm_apply_apply q)
        have h : (F.map (𝟙 W : W ⟶ W).unop).op = 𝟙 (op (F.obj W.unop)) :=
          congrArg Quiver.Hom.op (F.map_id W.unop)
        rw [h]
        exact ConcreteCategory.congr_hom (P.torsor.sheaf.obj.map_id _) _
      map_comp := fun {W W' W''} f g => ConcreteCategory.hom_ext _ _ fun q => by
        refine congrArg (θ W''.unop).symm ?_
        refine Eq.trans ?_ (congrArg (P.torsor.sheaf.obj.map (F.map g.unop).op)
          ((θ W'.unop).apply_symm_apply _).symm)
        have h : (F.map (f ≫ g).unop).op = (F.map f.unop).op ≫ (F.map g.unop).op :=
          congrArg Quiver.Hom.op (F.map_comp g.unop f.unop)
        rw [h]
        exact ConcreteCategory.congr_hom (P.torsor.sheaf.obj.map_comp _ _) _ }
  have hθ {W W' : D} (f : W ⟶ W') (q : S.obj (op W')) :
      θ W (S.map f.op q) = P.torsor.sheaf.obj.map (F.map f).op (θ W' q) :=
    (θ W).apply_symm_apply _
  have hS : Presheaf.IsSheaf K S := by
    rw [isSheaf_iff_isSheaf_of_type]
    intro X R hR
    have h := (isSheaf_iff_isSheaf_of_type K _).1
      ((F.sheafPushforwardContinuous (Type w') K K').obj P.torsor.sheaf).property R hR
    refine Presieve.isSheafFor_of_nat_equiv (fun W => (θ W).symm) (fun {W W'} f x => ?_) h
    refine (θ W).injective ?_
    refine ((θ W).apply_symm_apply _).trans (Eq.trans ?_ (hθ f _).symm)
    exact congrArg (P.torsor.sheaf.obj.map (F.map f).op) ((θ W').apply_symm_apply x).symm
  let e (W : D) : ((abelianSheafToGrpSheaf K).obj A).obj.obj (op W) ≃*
      ((abelianSheafToGrpSheaf K').obj A').obj.obj (op (F.obj W)) :=
    (abelianSheafToGrpSheafObjEquiv A (op W)).symm.trans
      ((AddEquiv.toMultiplicative (a W).symm).trans
        (abelianSheafToGrpSheafObjEquiv A' (op (F.obj W))))
  have he (W : D) (x : A.obj.obj (op W)) :
      e W (abelianSheafToGrpSheafObjEquiv A (op W) (Multiplicative.ofAdd x)) =
        abelianSheafToGrpSheafObjEquiv A' (op (F.obj W)) (Multiplicative.ofAdd ((a W).symm x)) := by
    change abelianSheafToGrpSheafObjEquiv A' (op (F.obj W)) (AddEquiv.toMultiplicative (a W).symm
      ((abelianSheafToGrpSheafObjEquiv A (op W)).symm
        (abelianSheafToGrpSheafObjEquiv A (op W) (Multiplicative.ofAdd x)))) = _
    rw [MulEquiv.symm_apply_apply]
    rfl
  have hen {W W' : D} (f : W ⟶ W') (g : ((abelianSheafToGrpSheaf K).obj A).obj.obj (op W')) :
      e W (((abelianSheafToGrpSheaf K).obj A).obj.map f.op g) =
        ((abelianSheafToGrpSheaf K').obj A').obj.map (F.map f).op (e W' g) := by
    obtain ⟨x, rfl⟩ := (abelianSheafToGrpSheafObjEquiv A (op W')).surjective g
    refine (congrArg (e W) (abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv
      A f.op x)).trans ((he W _).trans ?_)
    refine Eq.trans ?_ (congrArg _ (he W' x.toAdd)).symm
    refine Eq.trans ?_ (abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv
      A' (F.map f).op _).symm
    refine congrArg (fun t => abelianSheafToGrpSheafObjEquiv A' (op (F.obj W))
      (Multiplicative.ofAdd t)) ((a W).injective ?_)
    refine ((a W).apply_symm_apply _).trans (Eq.trans ?_ (ha f _).symm)
    exact congrArg (A.obj.map f.op) ((a W').apply_symm_apply x.toAdd).symm
  let act (W : Dᵒᵖ) : MulAction (((abelianSheafToGrpSheaf K).obj A).obj.obj W) (S.obj W) :=
    { smul := fun g q => (θ W.unop).symm (e W.unop g • θ W.unop q)
      one_smul := fun q => by
        change (θ W.unop).symm (e W.unop 1 • θ W.unop q) = q
        rw [map_one, one_smul, Equiv.symm_apply_apply]
      mul_smul := fun g h q => by
        change (θ W.unop).symm (e W.unop (g * h) • θ W.unop q) =
          (θ W.unop).symm (e W.unop g • θ W.unop ((θ W.unop).symm (e W.unop h • θ W.unop q)))
        rw [map_mul, mul_smul, Equiv.apply_symm_apply] }
  have hact (W : D) (g : ((abelianSheafToGrpSheaf K).obj A).obj.obj (op W)) (q : S.obj (op W)) :
      θ W (@HSMul.hSMul _ _ _ (@instHSMul _ _ (act (op W)).toSMul) g q) = e W g • θ W q :=
    (θ W).apply_symm_apply _
  let T : Sheaf.Torsor ((abelianSheafToGrpSheaf K).obj A) :=
    { sheaf := ⟨S, hS⟩
      mulAction := act
      map_smul := fun W W' f g q => by
        refine (θ W'.unop).injective ?_
        refine (hθ f.unop _).trans (Eq.trans ?_ (hact W'.unop _ _).symm)
        refine (congrArg (P.torsor.sheaf.obj.map (F.map f.unop).op) (hact W.unop g q)).trans ?_
        refine (P.torsor.map_smul _ _ _).trans ?_
        exact congrArg₂ (fun s t => s • t) (hen f.unop g).symm (hθ f.unop q).symm
      coversTop := fun W => by
        refine K.superset_covering ?_ (F.cover_lift K K' (P.torsor.coversTop (F.obj W)))
        rintro Z f ⟨⟨Y, hY⟩, ⟨h⟩⟩
        exact ⟨⟨Z, ⟨(θ Z).symm (P.torsor.sheaf.obj.map h.op hY.some)⟩⟩, ⟨𝟙 Z⟩⟩
      bijective := fun W => by
        have h := P.torsor.bijective (op (F.obj W.unop))
        have h1 := (((e W.unop).toEquiv.prodCongr (θ W.unop)).trans
          ((Equiv.ofBijective _ h).trans
            ((Equiv.refl _).prodCongr (Equiv.refl _)))).bijective
        have h2 := (((θ W.unop).prodCongr (θ W.unop)).symm.bijective).comp h1
        refine (congrArg Function.Bijective (funext fun x => ?_)).mp h2
        exact Prod.ext rfl ((θ W.unop).symm_apply_apply x.2) }
  refine ⟨⟨T, fun W q => b W (P.toB (F.obj W) (θ W q)), fun {W W'} f q => ?_, fun W x q => ?_⟩, θ,
    fun f q => hθ f q, fun W x q => ?_, fun W q => rfl⟩
  · refine (hb f _).symm.trans (congrArg (b W) ?_)
    refine (P.toB_natural (F.map f) _).trans (congrArg (P.toB (F.obj W)) (hθ f q).symm)
  · refine (congrArg (fun t => b W (P.toB (F.obj W) t)) ((hact W _ q).trans
      (congrArg (· • θ W q) (he W x)))).trans ?_
    refine (congrArg (b W) (P.equivariant (F.obj W) _ _)).trans ((map_add _ _ _).trans ?_)
    refine congrArg (· + _) ((hd W _).trans ?_)
    exact congrArg (d.hom.app (op W)) ((a W).apply_symm_apply x)
  · refine (hact W _ q).trans (congrArg (· • θ W q) ((he W _).trans ?_))
    exact congrArg (fun t => abelianSheafToGrpSheafObjEquiv A' (op (F.obj W))
      (Multiplicative.ofAdd t)) ((a W).symm_apply_apply x)

end HodgeAtoms.Stack
