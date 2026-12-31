module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

/-! # Functor laws of the open-restriction diagram into the category of `P`-charts: composites -/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For a pseudofunctor `Y` on schemes, a property `P` of scheme morphisms, a scheme `U`,
a morphism `u : h_U ⟶ Y`, a functor `C` from the opens of `U` to schemes with compatible maps
`incl W : C(W) ⟶ U`, and an assignment of `P`-charts `obj W` of `Y` with algebraic space
`C(W)` and morphism `h_{C(W)} ⟶ h_U ⟶ Y`, and of arrows `m i : obj W ⟶ obj V` with underlying
morphism `C(i)` and modification components the image under `u` of the canonical isomorphism
induced by equality of the `B`-points `x ≫ incl W = (x ≫ C(i)) ≫ incl V` of `U`: the
modification component of the arrow assigned to a composite inclusion `i ≫ j` is
(heterogeneously) equal to that of the composite `m i ≫ m j` in the category of `P`-charts. -/
@[blueprint "def.stack_layer.users.dm_stacks.alpha_comp"]
theorem openRestriction_functorLaws_alpha_comp (Y : SchPseudofunctor.{u})
    {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop} (U : Scheme.{u})
    (u : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans Y)
    (C : U.Opens ⥤ Scheme.{u}) (incl : ∀ W, C.obj W ⟶ U)
    (hinc : ∀ {W V} (i : W ⟶ V), C.map i ≫ incl V = incl W)
    (obj : U.Opens → AlgebraicSpaceEtaleObject Y P)
    (hV : ∀ W, (obj W).V = AlgSpace.ofScheme.obj (C.obj W))
    (hv : ∀ W, HEq (obj W).v (Pseudofunctor.StrongTrans.vcomp
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (incl W))) u))
    (m : ∀ {W V}, (W ⟶ V) → (obj W ⟶ obj V))
    (hmφ : ∀ {W V} (i : W ⟶ V), HEq (EtaleSiteHom.φ (m i)) (AlgSpace.ofScheme.map (C.map i)))
    (hmα : ∀ {W V} (i : W ⟶ V) (B : Scheme.{u}ᵒᵖ) (x : B.unop ⟶ C.obj W),
      HEq ((EtaleSiteHom.α (m i)) B
        (cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) (hV W)).symm x))
        ((u.app ⟨B⟩).toFunctor.mapIso
          (eqToIso (congrArg (fun x => ULift.up.{u + 1} (Discrete.mk x))
            (show x ≫ incl W = (x ≫ C.map i) ≫ incl V from by
              rw [Category.assoc, hinc])))))
    {W V Z : U.Opens} (i : W ⟶ V) (j : V ⟶ Z) (B : Scheme.{u}ᵒᵖ)
    (x : (obj W).V.obj.obj B) :
    HEq (EtaleSiteHom.α (m (i ≫ j)) B x) (EtaleSiteHom.α (m i ≫ m j) B x) := by
  have pointEq : ∀ {W' V' : U.Opens} (i' : W' ⟶ V') (AW AV : AlgSpace.{u})
      (hW' : AW = AlgSpace.ofScheme.obj (C.obj W'))
      (hV' : AV = AlgSpace.ofScheme.obj (C.obj V')) (φ : AW ⟶ AV)
      (hφ : HEq φ (AlgSpace.ofScheme.map (C.map i'))) (xx : AW.obj.obj B),
      φ.hom.app B xx =
        cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) hV').symm
          (cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) hW') xx ≫ C.map i') := by
    intro W' V' i' AW AV hW' hV' φ hφ xx
    subst hW'; subst hV'
    have hφe : φ = AlgSpace.ofScheme.map (C.map i') := eq_of_heq hφ
    subst hφe
    rfl
  have appEq : ∀ {W' : U.Opens} (AW : AlgSpace.{u})
      (hAW : AW = AlgSpace.ofScheme.obj (C.obj W'))
      (t : (ofAlgSpace AW).toSchPseudofunctor.StrongTrans Y)
      (ht : HEq t (Pseudofunctor.StrongTrans.vcomp
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (incl W'))) u))
      (xx : AW.obj.obj B),
      (t.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk xx)) =
        (u.app ⟨B⟩).toFunctor.obj
          (ULift.up (Discrete.mk (cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) hAW) xx ≫
            incl W'))) := by
    intro W' AW hAW t ht xx
    subst hAW
    have hte : t = (Pseudofunctor.StrongTrans.vcomp
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (incl W'))) u) :=
      eq_of_heq ht
    subst hte
    rfl
  have castSymmCast : ∀ {α β : Type u} (h : α = β) (xx : α), cast h.symm (cast h xx) = xx := by
    intro α β h xx
    cases h
    rfl
  have castCastSymm : ∀ {α β : Type u} (h : α = β) (xx : β), cast h (cast h.symm xx) = xx := by
    intro α β h xx
    cases h
    rfl
  have α_of : ∀ {UU VV : AlgebraicSpaceEtaleObject Y P} (φ : UU.V ⟶ VV.V)
      (α : ∀ (T : Scheme.{u}ᵒᵖ) (xx : UU.V.obj.obj T),
        (UU.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk xx)) ≅
          (VV.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (φ.hom.app T xx))))
      (nat : _) (T : Scheme.{u}ᵒᵖ) (xx : UU.V.obj.obj T),
      (EtaleSiteHom.ofComponents φ α nat).α T xx = α T xx := by
    intro UU VV φ α nat T xx
    apply Iso.ext
    change (Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp (EtaleSiteHom.ofComponents φ α nat).iso ⟨T⟩)).hom.app
        (ULift.up (Discrete.mk xx)) = (α T xx).hom
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  have α_comp_le : ∀ {UU VV WW : AlgebraicSpaceEtaleObject Y P} (f : UU ⟶ VV) (g : VV ⟶ WW)
      (xx : UU.V.obj.obj B),
      EtaleSiteHom.α (f ≫ g) B xx =
        EtaleSiteHom.α f B xx ≪≫
          EtaleSiteHom.α g B ((EtaleSiteHom.φ f).hom.app B xx) := by
    intro UU VV WW f g xx
    exact α_of (EtaleSiteHom.φ f ≫ EtaleSiteHom.φ g)
      (fun T yy => EtaleSiteHom.α f T yy ≪≫ EtaleSiteHom.α g T ((EtaleSiteHom.φ f).hom.app T yy)) _ B xx
  have heqIsoTrans : ∀ {P Q R P' Q' R' : Y.obj ⟨B⟩} (hP : P = P')
      (hQ : Q = Q') (hR : R = R') {a : P ≅ Q} {a' : P' ≅ Q'} {b : Q ≅ R} {b' : Q' ≅ R'},
      a ≍ a' → b ≍ b' → a ≪≫ b ≍ a' ≪≫ b' := by
    intro P Q R P' Q' R' hP hQ hR a a' b b' ha hb
    subst hP; subst hQ; subst hR
    have hae : a = a' := eq_of_heq ha
    have hbe : b = b' := eq_of_heq hb
    subst hae; subst hbe
    rfl
  have heqTransEq : ∀ {P Q Q' : Y.obj ⟨B⟩} (ii : P ≅ Q) (h : Q = Q'),
      ii ≍ ii ≪≫ eqToIso h := by
    intro P Q Q' ii h
    subst h
    simp
  have mapHeq : ∀ {P Q R S : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨B⟩}
      (p : P = Q) (q : Q = R) (r : P = S) (h : R = S),
      ((u.app ⟨B⟩).toFunctor.mapIso (eqToIso p)) ≪≫
        ((u.app ⟨B⟩).toFunctor.mapIso (eqToIso q)) ≍
        ((u.app ⟨B⟩).toFunctor.mapIso (eqToIso r)) := by
    intro P Q R S p q r h
    have hD : ((u.app ⟨B⟩).toFunctor.obj R) = ((u.app ⟨B⟩).toFunctor.obj S) := congrArg _ h
    have eq1 : ((u.app ⟨B⟩).toFunctor.mapIso (eqToIso p)) ≪≫
          ((u.app ⟨B⟩).toFunctor.mapIso (eqToIso q)) =
        ((u.app ⟨B⟩).toFunctor.mapIso (eqToIso (p.trans q))) := eqToIso_map_trans _ p q
    have eq2 : (((u.app ⟨B⟩).toFunctor.mapIso (eqToIso p)) ≪≫
          ((u.app ⟨B⟩).toFunctor.mapIso (eqToIso q))) ≪≫ eqToIso hD =
        ((u.app ⟨B⟩).toFunctor.mapIso (eqToIso r)) := by
      rw [eq1]
      have hh : eqToIso hD = ((u.app ⟨B⟩).toFunctor.mapIso (eqToIso h)) :=
        (eqToIso_map _ h).symm
      rw [hh, eqToIso_map_trans]
    exact (heqTransEq ((((u.app ⟨B⟩).toFunctor.mapIso (eqToIso p)) ≪≫
        ((u.app ⟨B⟩).toFunctor.mapIso (eqToIso q)))) hD).trans (heq_of_eq eq2)
  obtain ⟨x₀, hx₀⟩ : ∃ (x₀ : B.unop ⟶ C.obj W),
      x₀ = cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) (hV W)) x :=
    ⟨cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) (hV W)) x, rfl⟩
  have hcastx₀ : cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) (hV W)).symm x₀ = x :=
    (congrArg (fun z : B.unop ⟶ C.obj W =>
      cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) (hV W)).symm z) hx₀).trans
        (castSymmCast _ _)
  have hφi : (EtaleSiteHom.φ (m i)).hom.app B x =
      cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) (hV V)).symm
        (x₀ ≫ C.map i) := by
    have hh := pointEq i (obj W).V (obj V).V (hV W) (hV V) (EtaleSiteHom.φ (m i)) (hmφ i) x
    have hc : cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) (hV W)) x ≫ C.map i =
        x₀ ≫ C.map i :=
      congrArg (fun z : B.unop ⟶ C.obj W => z ≫ C.map i) hx₀.symm
    have hF : cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) (hV V)).symm
          (cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) (hV W)) x ≫ C.map i) =
        cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) (hV V)).symm (x₀ ≫ C.map i) :=
      congrArg (fun z : B.unop ⟶ C.obj V =>
        cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) (hV V)).symm z) hc
    exact hh.trans hF
  have hcasty : cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) (hV V))
      ((EtaleSiteHom.φ (m i)).hom.app B x) = x₀ ≫ C.map i :=
    (congrArg (fun z : ((obj V).V).obj.obj B =>
      cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) (hV V)) z) hφi).trans
        (castCastSymm _ _)
  have hφj : (EtaleSiteHom.φ (m j)).hom.app B ((EtaleSiteHom.φ (m i)).hom.app B x) =
      cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) (hV Z)).symm
        ((x₀ ≫ C.map i) ≫ C.map j) := by
    have hh := pointEq j (obj V).V (obj Z).V (hV V) (hV Z) (EtaleSiteHom.φ (m j)) (hmφ j)
      ((EtaleSiteHom.φ (m i)).hom.app B x)
    have hF : cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) (hV Z)).symm
          (cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) (hV V))
            ((EtaleSiteHom.φ (m i)).hom.app B x) ≫ C.map j) =
        cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) (hV Z)).symm
          ((x₀ ≫ C.map i) ≫ C.map j) :=
      congrArg (fun z : B.unop ⟶ C.obj V =>
        cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) (hV Z)).symm (z ≫ C.map j)) hcasty
    exact hh.trans hF
  have hcastz : cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) (hV Z))
      ((EtaleSiteHom.φ (m j)).hom.app B ((EtaleSiteHom.φ (m i)).hom.app B x)) =
      (x₀ ≫ C.map i) ≫ C.map j :=
    (congrArg (fun z : ((obj Z).V).obj.obj B =>
      cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) (hV Z)) z) hφj).trans
        (castCastSymm _ _)
  have hA : ((obj W).v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk x)) =
      (u.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk (x₀ ≫ incl W))) := by
    have hh := appEq (obj W).V (hV W) (obj W).v (hv W) x
    have hc : cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) (hV W)) x ≫ incl W =
        x₀ ≫ incl W :=
      congrArg (fun z : B.unop ⟶ C.obj W => z ≫ incl W) hx₀.symm
    have hF : (u.app ⟨B⟩).toFunctor.obj
          (ULift.up (Discrete.mk (cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) (hV W)) x ≫
            incl W))) =
        (u.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk (x₀ ≫ incl W))) :=
      congrArg (fun z : B.unop ⟶ U => (u.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk z))) hc
    exact hh.trans hF
  have hB : ((obj V).v.app ⟨B⟩).toFunctor.obj
        (ULift.up (Discrete.mk ((EtaleSiteHom.φ (m i)).hom.app B x))) =
      (u.app ⟨B⟩).toFunctor.obj
        (ULift.up (Discrete.mk ((x₀ ≫ C.map i) ≫ incl V))) := by
    have hh := appEq (obj V).V (hV V) (obj V).v (hv V) ((EtaleSiteHom.φ (m i)).hom.app B x)
    have hF : (u.app ⟨B⟩).toFunctor.obj
          (ULift.up (Discrete.mk
            (cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) (hV V))
              ((EtaleSiteHom.φ (m i)).hom.app B x) ≫ incl V))) =
        (u.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk ((x₀ ≫ C.map i) ≫ incl V))) :=
      congrArg (fun z : B.unop ⟶ C.obj V =>
        (u.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk (z ≫ incl V)))) hcasty
    exact hh.trans hF
  have hD : ((obj Z).v.app ⟨B⟩).toFunctor.obj
        (ULift.up (Discrete.mk
          ((EtaleSiteHom.φ (m j)).hom.app B ((EtaleSiteHom.φ (m i)).hom.app B x)))) =
      (u.app ⟨B⟩).toFunctor.obj
        (ULift.up (Discrete.mk (((x₀ ≫ C.map i) ≫ C.map j) ≫ incl Z))) := by
    have hh := appEq (obj Z).V (hV Z) (obj Z).v (hv Z)
      ((EtaleSiteHom.φ (m j)).hom.app B ((EtaleSiteHom.φ (m i)).hom.app B x))
    have hF : (u.app ⟨B⟩).toFunctor.obj
          (ULift.up (Discrete.mk
            (cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) (hV Z))
              ((EtaleSiteHom.φ (m j)).hom.app B ((EtaleSiteHom.φ (m i)).hom.app B x)) ≫ incl Z))) =
        (u.app ⟨B⟩).toFunctor.obj
          (ULift.up (Discrete.mk (((x₀ ≫ C.map i) ≫ C.map j) ≫ incl Z))) :=
      congrArg (fun z : B.unop ⟶ C.obj Z =>
        (u.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk (z ≫ incl Z)))) hcastz
    exact hh.trans hF
  have hiα : HEq (EtaleSiteHom.α (m i) B x)
      ((u.app ⟨B⟩).toFunctor.mapIso
        (eqToIso (congrArg (fun xx => ULift.up.{u + 1} (Discrete.mk xx))
          (show x₀ ≫ incl W = (x₀ ≫ C.map i) ≫ incl V from by
            rw [Category.assoc, hinc])))) := by
    have hh := hmα i B x₀
    rw [hcastx₀] at hh
    exact hh
  have hjα : HEq (EtaleSiteHom.α (m j) B ((EtaleSiteHom.φ (m i)).hom.app B x))
      ((u.app ⟨B⟩).toFunctor.mapIso
        (eqToIso (congrArg (fun xx => ULift.up.{u + 1} (Discrete.mk xx))
          (show (x₀ ≫ C.map i) ≫ incl V = ((x₀ ≫ C.map i) ≫ C.map j) ≫ incl Z from by
            conv_rhs => rw [Category.assoc, hinc])))) := by
    have hh := hmα j B (x₀ ≫ C.map i)
    rw [← hφi] at hh
    exact hh
  have hijα : HEq (EtaleSiteHom.α (m (i ≫ j)) B x)
      ((u.app ⟨B⟩).toFunctor.mapIso
        (eqToIso (congrArg (fun xx => ULift.up.{u + 1} (Discrete.mk xx))
          (show x₀ ≫ incl W = (x₀ ≫ C.map (i ≫ j)) ≫ incl Z from by
            rw [Category.assoc, hinc])))) := by
    have hh := hmα (i ≫ j) B x₀
    rw [hcastx₀] at hh
    exact hh
  have hmorph : (((x₀ ≫ C.map i) ≫ C.map j) ≫ incl Z) = ((x₀ ≫ C.map (i ≫ j)) ≫ incl Z) := by
    conv_rhs => rw [C.map_comp, ← Category.assoc]
  have hMapHeq : ((u.app ⟨B⟩).toFunctor.mapIso
        (eqToIso (congrArg (fun xx => ULift.up.{u + 1} (Discrete.mk xx))
          (show x₀ ≫ incl W = (x₀ ≫ C.map i) ≫ incl V from by
            rw [Category.assoc, hinc])))) ≪≫
      ((u.app ⟨B⟩).toFunctor.mapIso
        (eqToIso (congrArg (fun xx => ULift.up.{u + 1} (Discrete.mk xx))
          (show (x₀ ≫ C.map i) ≫ incl V = ((x₀ ≫ C.map i) ≫ C.map j) ≫ incl Z from by
            conv_rhs => rw [Category.assoc, hinc])))) ≍
      ((u.app ⟨B⟩).toFunctor.mapIso
        (eqToIso (congrArg (fun xx => ULift.up.{u + 1} (Discrete.mk xx))
          (show x₀ ≫ incl W = (x₀ ≫ C.map (i ≫ j)) ≫ incl Z from by
            rw [Category.assoc, hinc])))) :=
    mapHeq _ _ _
      (congrArg (fun mm => ULift.up.{u + 1} (Discrete.mk mm)) hmorph)
  have hαTransHeq : EtaleSiteHom.α (m i) B x ≪≫
        EtaleSiteHom.α (m j) B ((EtaleSiteHom.φ (m i)).hom.app B x) ≍
      ((u.app ⟨B⟩).toFunctor.mapIso
        (eqToIso (congrArg (fun xx => ULift.up.{u + 1} (Discrete.mk xx))
          (show x₀ ≫ incl W = (x₀ ≫ C.map i) ≫ incl V from by
            rw [Category.assoc, hinc])))) ≪≫
      ((u.app ⟨B⟩).toFunctor.mapIso
        (eqToIso (congrArg (fun xx => ULift.up.{u + 1} (Discrete.mk xx))
          (show (x₀ ≫ C.map i) ≫ incl V = ((x₀ ≫ C.map i) ≫ C.map j) ≫ incl Z from by
            conv_rhs => rw [Category.assoc, hinc])))) :=
    heqIsoTrans hA hB hD hiα hjα
  have hcompEq := α_comp_le (m i) (m j) x
  rw [hcompEq]
  exact hijα.trans (hMapHeq.symm.trans hαTransHeq.symm)

end HodgeAtoms.Stack
