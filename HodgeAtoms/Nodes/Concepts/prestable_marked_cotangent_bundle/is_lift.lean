module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.test_descent
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.linear_values
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.glue_affine
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.glue_ring
public import HodgeAtoms.Nodes.Concepts.marked_curve_infinitesimal_lifts

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Stack.MarkedCurveSections

namespace HodgeAtoms.Stack

universe u v

set_option backward.isDefEq.respectTransparency false

/-- A point over the thickening is a lift of the marking if its
restrictions come from marked lifts on schematic tests. -/
theorem markedLift_is_lift {n : ℕ} (i : Fin n)
    {R : CommRingCat.{u}} (y : Family n (Spec R)) (N : ModuleCat.{u} R) :
    letI {A : CommRingCat.{u}} (P : ModuleCat.{u} A) : Module (MulOpposite A) P :=
      Module.compHom P (RingEquiv.toOpposite A).symm.toRingHom
    letI {A : CommRingCat.{u}} (P : ModuleCat.{u} A) : IsCentralScalar A P := ⟨fun _ _ => rfl⟩
    let D {A : CommRingCat.{u}} (P : ModuleCat.{u} A) := CommRingCat.of (TrivSqZeroExt A P)
    let obj {R : CommRingCat.{u}} (x : Family n (Spec R)) :
        (markedCurveStack n).CoGrothendieck := ⟨Spec R, x⟩
    let schematic {R : CommRingCat.{u}} (x : Family n (Spec R)) : Prop :=
      ∃ (P : PointedPrestableFamily (Spec R) n)
        (e : (familyOf x).space.left.obj ≅ yoneda.obj P.total),
        e.hom ≫ yoneda.map P.toBase = (familyOf x).space.hom.hom ∧
        ∀ j, yoneda.map (P.marking j) ≫ e.inv = ((familyOf x).marking j).hom
    ∀ v : (familyOf y).space.left.obj.obj (op (Spec (D N))),
      (∀ (A : CommRingCat.{u}) (a : R ⟶ A) (x : Family n (Spec A)), schematic x →
        ∀ t : obj x ⟶ obj y, t.base = Spec.map a →
        ∀ (P : ModuleCat.{u} A) (g : TrivSqZeroExt R N →+* TrivSqZeroExt A P),
        (∀ r, g (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (a r)) →
        (∀ s, (g (TrivSqZeroExt.inr s)).fst = 0) →
        ∃ w : markedCurveInfinitesimalLifts (familyOf x) i P,
          let p := (familyHom t.fiber).left.hom ≫
            pullback.fst (familyOf y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom
          p.app (op (Spec (D P))) w.val =
            (familyOf y).space.left.obj.map (Spec.map (CommRingCat.ofHom g)).op v) →
      ∃ w : markedCurveInfinitesimalLifts (familyOf y) i N, w.val = v := by
  intro D obj schematic v hv
  let {A : CommRingCat.{u}} (P : ModuleCat.{u} A) : Module (MulOpposite A) P :=
    Module.compHom P (RingEquiv.toOpposite A).symm.toRingHom
  let {A : CommRingCat.{u}} (P : ModuleCat.{u} A) : IsCentralScalar A P := ⟨fun _ _ => rfl⟩
  let j {A : CommRingCat.{u}} (P : ModuleCat.{u} A) : A ⟶ D P :=
    CommRingCat.ofHom (TrivSqZeroExt.inlHom A P)
  let d {A : CommRingCat.{u}} (P : ModuleCat.{u} A) : D P ⟶ A :=
    CommRingCat.ofHom (TrivSqZeroExt.fstHom A A P).toRingHom
  have sep (S : CommRingCat.{u}) (ι : Type u) (A : ι → CommRingCat.{u}) (a : ∀ l, S ⟶ A l)
      (he : ∀ l, Etale (Spec.map (a l))) (hs : ∀ r : Spec S, ∃ l, ∃ s, Spec.map (a l) s = r)
      (F : Scheme.{u}ᵒᵖ ⥤ Type u) (hF : Presheaf.IsSheaf Scheme.fppfTopology F)
      (x y : F.obj (op (Spec S)))
      (h : ∀ l, F.map (Spec.map (a l)).op x = F.map (Spec.map (a l)).op y) : x = y := by
    have H := markedLift_glue_affine S ι A a he hs F hF
      (fun l => F.map (Spec.map (a l)).op y) (by
        intro l k B p q hpq
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
          ← Spec.map_comp, ← Spec.map_comp, hpq])
    exact H.unique h (fun _ => rfl)
  obtain ⟨ι, A, a, he, hs, ha⟩ := markedLift_affine_cover (familyOf y)
  obtain ⟨P, g, hp, hgr, he', hs'⟩ := markedLift_split_cover R N ι A a he hs
  let G (l : ι) : D N ⟶ D (P l) := CommRingCat.ofHom (g l)
  let X (l : ι) : Family n (Spec (A l)) :=
    ((markedCurveStack n).map (Spec.map (a l)).op.toLoc).toFunctor.obj y
  let T (l : ι) : obj (X l) ⟶ obj y := ⟨Spec.map (a l), 𝟙 _⟩
  have gl (l : ι) (r : R) : g l (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (a l r) :=
    congrArg (fun f => f.hom r) (hp l).w.symm
  have hX (l : ι) : schematic (X l) := by
    obtain ⟨c, p, h⟩ := ha l
    exact markedLift_schematic_of_factor (T l) c p h
  let p (l : ι) := (familyHom (T l).fiber).left.hom ≫
    pullback.fst (familyOf y).space.hom.hom (AlgSpace.ofScheme.map (T l).base).hom
  let F := (familyOf y).space.left.obj
  have hw (l : ι) : ∃ w : markedCurveInfinitesimalLifts (familyOf (X l)) i (P l),
      (p l).app (op (Spec (D (P l)))) w.val = F.map (Spec.map (G l)).op v :=
    hv _ _ _ (hX l) (T l) rfl (P l) (g l) (gl l) (hgr l)
  refine ⟨⟨v, ?_, ?_⟩, rfl⟩
  · apply sep (D N) ι (fun l => D (P l)) G he' hs' (yoneda.obj (Spec R))
      ((AlgSpace.ofScheme.obj (Spec R)).property.isSheaf)
    intro l
    obtain ⟨w, hw⟩ := hw l
    let U := Spec (D (P l))
    have h := (familyOf y).space.hom.hom.naturality_apply (Spec.map (G l)).op v
    refine h.symm.trans ?_
    change (familyOf y).space.hom.hom.app (op U) (F.map _ v) = Spec.map (G l) ≫ Spec.map (j N)
    rw [← hw]
    refine (congrArg (fun r => r.app (op U) w.val) (markedLift_arrow_cartesian (T l)).1.w).trans ?_
    change (familyOf (X l)).space.hom.hom.app (op U) w.val ≫ Spec.map (a l) = _
    refine (congrArg (fun r => r ≫ Spec.map (a l)) w.property.1).trans ?_
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (hp l).w
  · apply sep R ι A a he hs F (familyOf y).space.left.property.isSheaf
    intro l
    obtain ⟨w, hw⟩ := hw l
    have hk : Spec.map (a l) ≫ Spec.map (d N) = Spec.map (d (P l)) ≫ Spec.map (G l) := by
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      symm
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro z
      change (g l z).fst = a l z.fst
      conv_lhs => rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq z, map_add, gl]
      rw [TrivSqZeroExt.fst_add, hgr, add_zero]
      rfl
    change F.map (Spec.map (a l)).op (F.map (Spec.map (d N)).op v) = _
    rw [← Functor.map_comp_apply, ← op_comp, hk, op_comp, Functor.map_comp_apply, ← hw]
    refine ((p l).naturality_apply (Spec.map (d (P l))).op w.val).symm.trans ?_
    erw [w.property.2]
    refine (congrArg (fun r => r.app (op (Spec (A l))) (𝟙 _))
      ((markedLift_arrow_cartesian (T l)).2 i)).trans ?_
    refine Eq.trans ?_ (congrArg (fun r => r (𝟙 (Spec R)))
      (((familyOf y).marking i).hom.naturality (Spec.map (a l)).op))
    change ((familyOf y).marking i).hom.app _ (𝟙 _ ≫ Spec.map (a l)) =
      ((familyOf y).marking i).hom.app _ (Spec.map (a l) ≫ 𝟙 _)
    rw [Category.id_comp, Category.comp_id]

end HodgeAtoms.Stack
