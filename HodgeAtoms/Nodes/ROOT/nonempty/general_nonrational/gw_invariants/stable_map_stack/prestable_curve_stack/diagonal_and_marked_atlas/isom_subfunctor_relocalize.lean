module

public import StacksFrontier.AlgebraicGeometry.Artin.ContractionSolutionCurveFamilyRelocalize
public import StacksFrontier.AlgebraicGeometry.Quot.ComplexesStackFiniteTypeReduction
public import StacksFrontier.AlgebraicGeometry.Quot.StackOfSpacesDiagonal
public import StacksFrontier.AlgebraicGeometry.Quot.IsomorphismLocusInRelativeMorphisms

public noncomputable section
open CategoryTheory CategoryTheory.Limits Stacks.AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u

open Stacks.AlgebraicGeometry.Space
section
variable {B : BigFppfSite.{u}} {T S : _root_.AlgebraicGeometry.Scheme.{u}}
  {hT : B.Contains T} {hS : B.Contains S}
variable {Q A F G : ((BigFppfOver B T hT)ᵒᵖ ⥤ Type u)} {R W : ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u)}
  (E : (((BigFppfOver B T hT)ᵒᵖ ⥤ Type u)) ≌ Over R) (t : IsTerminal Q)
  {b : W ⟶ R} (e : E.functor.obj A ≅ Over.mk b)

include t in
private theorem sliceRelativePullback (a : A ⟶ Q) (z : F ⟶ Q) :
    IsPullback ((E.functor ⋙ Over.forget R).map (pullback.fst a z) ≫ e.hom.left)
      ((E.functor ⋙ Over.forget R).map (pullback.snd a z)) b (E.functor.obj F).hom := by
  let i := (t.isTerminalObj E.functor _).uniqueUpToIso Over.mkIdTerminal
  have hi : i.hom.left = (E.functor.obj Q).hom := by
    simpa using Over.w i.hom
  refine ((IsPullback.of_hasPullback a z).map (E.functor ⋙ Over.forget R)).of_iso (Iso.refl _)
    ((Over.forget R).mapIso e) (Iso.refl _) ((Over.forget R).mapIso i) ?_ ?_ ?_ ?_
  · exact (Category.id_comp _).symm
  · simp
  · change (E.functor.map a).left ≫ i.hom.left = e.hom.left ≫ b
    rw [hi, Over.w]
    exact (Over.w e.hom).symm
  · change (E.functor.map z).left ≫ i.hom.left = 𝟙 _ ≫ _
    rw [hi, Over.w, Category.id_comp]

variable {z : F ⟶ Q} {x : G ⟶ Q}

@[local implicit_reducible]
private def sliceRelativePush (p : (RelativeMorphism B T hT F G Q z x A)) : (RelativeMorphism B S hS (E.functor.obj F).left (E.functor.obj G).left R (E.functor.obj F).hom (E.functor.obj G).hom W) where
  base := b
  morphism := (sliceRelativePullback E t e p.base z).isoPullback.inv ≫ (E.functor ⋙ Over.forget R).map p.morphism
  commutes := by
    let H := sliceRelativePullback E t e p.base z
    have hw : (E.functor ⋙ Over.forget R).map p.morphism ≫ (E.functor.obj G).hom =
        (E.functor ⋙ Over.forget R).map (pullback.snd p.base z) ≫ (E.functor.obj F).hom :=
      (Over.w (E.functor.map p.morphism)).trans (Over.w (E.functor.map _)).symm
    rw [Category.assoc, hw, ← Category.assoc, H.isoPullback_inv_snd]

private theorem sliceRelativePush_bijective :
    Function.Bijective (fun p : (RelativeMorphism B T hT F G Q z x A) => (⟨sliceRelativePush E t e p, rfl⟩ :
      {q : (RelativeMorphism B S hS (E.functor.obj F).left (E.functor.obj G).left R (E.functor.obj F).hom (E.functor.obj G).hom W) // q.base = b})) := by
  constructor
  · rintro ⟨a,m,h⟩ ⟨a',m',h'⟩ he
    obtain rfl := t.hom_ext a a'
    have hh := congrArg Subtype.val he
    change sliceRelativePush E t e _ = sliceRelativePush E t e _ at hh
    simp only [sliceRelativePush, RelativeMorphism.mk.injEq, heq_eq_eq, true_and] at hh
    have hm : m = m' := (E.functor ⋙ Over.forget R).map_injective
      ((cancel_epi (sliceRelativePullback E t e a z).isoPullback.inv).mp hh)
    subst m'
    rfl
  · rintro ⟨⟨b',m,h⟩,hb⟩
    change b' = b at hb
    subst b'
    let a := t.from A
    let H := sliceRelativePullback E t e a z
    let k : E.functor.obj (pullback a z) ⟶ E.functor.obj G :=
      Over.homMk (H.isoPullback.hom ≫ m) (by
        rw [Category.assoc, h, ← Category.assoc, H.isoPullback_hom_snd]
        exact Over.w (E.functor.map _))
    refine ⟨⟨a, E.functor.preimage k, t.hom_ext _ _⟩, Subtype.ext ?_⟩
    have hk : (E.functor ⋙ Over.forget R).map (E.functor.preimage k) = H.isoPullback.hom ≫ m :=
      congrArg (fun f => (Over.forget R).map f) (E.functor.map_preimage k)
    change sliceRelativePush E t e _ = RelativeMorphism.mk _ _ _
    simp only [sliceRelativePush, RelativeMorphism.mk.injEq, heq_eq_eq, true_and, hk]
    exact H.isoPullback.inv_hom_id_assoc m

private theorem sliceRelativePush_iso (p : (RelativeMorphism B T hT F G Q z x A)) :
    (sliceRelativePush E t e p).IsRelativeIso ↔ p.IsRelativeIso := by
  let H := sliceRelativePullback E t e p.base z
  let K := sliceRelativePullback E t e p.base x
  have he : (sliceRelativePush E t e p).baseChangeMap =
      H.isoPullback.inv ≫ (E.functor ⋙ Over.forget R).map p.baseChangeMap ≫ K.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [RelativeMorphism.baseChangeMap_comp_fst]
      dsimp only [sliceRelativePush]
      rw [Category.assoc, Category.assoc,
        K.isoPullback_hom_fst, ← Category.assoc ((E.functor ⋙ Over.forget R).map _), ← Functor.map_comp,
        RelativeMorphism.baseChangeMap_comp_fst, H.isoPullback_inv_fst]
    · rw [RelativeMorphism.baseChangeMap_comp_snd]
      dsimp only [sliceRelativePush]
      rw [Category.assoc, Category.assoc,
        K.isoPullback_hom_snd, ← Functor.map_comp, RelativeMorphism.baseChangeMap_comp_snd]
  unfold RelativeMorphism.IsRelativeIso
  rw [he, isIso_comp_left_iff, isIso_comp_right_iff]
  exact ⟨fun h => by exact isIso_of_reflects_iso p.baseChangeMap (E.functor ⋙ Over.forget R),
    fun h => by infer_instance⟩

private theorem sliceRelativePush_restrict {A' : (BigFppfOver B T hT)ᵒᵖ ⥤ Type u}
    {W' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {b' : W' ⟶ R}
    (e' : E.functor.obj A' ≅ Over.mk b') (u : A' ⟶ A) (v : W' ⟶ W)
    (hb : b' = v ≫ b) (hu : (E.functor.map u).left ≫ e.hom.left = e'.hom.left ≫ v)
    (p : RelativeMorphism B T hT F G Q z x A) :
    sliceRelativePush E t e' (p.restrict u) = (sliceRelativePush E t e p).restrict v := by
  subst b'
  let D := E.functor ⋙ Over.forget R
  let H := sliceRelativePullback E t e p.base z
  let K := sliceRelativePullback E t e' (u ≫ p.base) z
  let k := pullback.map (u ≫ p.base) z p.base z u (𝟙 _) (𝟙 _) (by simp) (by simp)
  let l := pullback.map (v ≫ b) (E.functor.obj F).hom b (E.functor.obj F).hom
    v (𝟙 _) (𝟙 _) (by simp) (by simp)
  change D.map u ≫ e.hom.left = e'.hom.left ≫ v at hu
  have h : D.map k ≫ H.isoPullback.hom = K.isoPullback.hom ≫ l := by
    apply pullback.hom_ext
    · dsimp only [k,l]
      rw [Category.assoc, H.isoPullback_hom_fst, Category.assoc K.isoPullback.hom, Stacks.CategoryTheory.Limits.pullback.map_fst,
        ← Category.assoc, ← Functor.map_comp, Stacks.CategoryTheory.Limits.pullback.map_fst, Functor.map_comp,
        Category.assoc, hu, ← Category.assoc, ← Category.assoc K.isoPullback.hom,
        K.isoPullback_hom_fst]
    · dsimp only [k,l]
      rw [Category.assoc, H.isoPullback_hom_snd, Category.assoc K.isoPullback.hom, Stacks.CategoryTheory.Limits.pullback.map_snd,
        Category.comp_id (pullback.snd _ _), ← Functor.map_comp,
        Stacks.CategoryTheory.Limits.pullback.map_snd, Category.comp_id (pullback.snd _ _),
        K.isoPullback_hom_snd]
  refine RelativeMorphism.ext_of_base_eq (p := sliceRelativePush E t e' (p.restrict u))
    (q := (sliceRelativePush E t e p).restrict v) rfl ?_
  change K.isoPullback.inv ≫ D.map (k ≫ p.morphism) =
    (pullback.congrHom (rfl : v ≫ b = v ≫ b) (rfl : (E.functor.obj F).hom = _)).hom ≫
      l ≫ H.isoPullback.inv ≫ D.map p.morphism
  have hid : (pullback.congrHom (rfl : v ≫ b = v ≫ b)
      (rfl : (E.functor.obj F).hom = _)).hom = 𝟙 _ := by
    apply pullback.hom_ext <;> simp
  rw [hid, Category.id_comp, Functor.map_comp, ← Category.assoc,
    ← Category.assoc l]
  congr 1
  apply (cancel_epi K.isoPullback.hom).mp
  apply (cancel_mono H.isoPullback.hom).mp
  simp only [Iso.hom_inv_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, h]

end

private def sliceRelativeYoneda
    {B : BigFppfSite.{u}} {T S : _root_.AlgebraicGeometry.Scheme.{u}}
    {hT : B.Contains T} {hS : B.Contains S} (g : B.obj hT ⟶ B.obj hS)
    {W : BigFppfOver B S hS} (b : W ⟶ Over.mk g) :
    (smallerBasePresheafEquivalence B T S hT hS g).functor.obj
      (yoneda.obj (Over.mk b.left)) ≅ Over.mk (yoneda.map b) := by
  refine Over.isoMk (NatIso.ofComponents (fun U => Equiv.toIso
    { toFun := fun p => Over.homMk p.2.left (by
        have h1 : p.2.left ≫ b.left = p.1.left := Over.w p.2
        have h2 : p.1.left ≫ g = U.unop.hom := Over.w p.1
        have h3 : b.left ≫ g = W.hom := Over.w b
        exact (congrArg (_ ≫ ·) h3).symm.trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) h1).trans h2)))
      invFun := fun m => ⟨m ≫ b, Over.homMk m.left rfl⟩
      left_inv := by
        rintro ⟨φ,k⟩
        have aux : ∀ (φ ψ : U.unop ⟶ Over.mk g)
            (i : Over.mk φ.left ⟶ Over.mk b.left) (j : Over.mk ψ.left ⟶ Over.mk b.left),
            φ = ψ → i.left = j.left → HEq i j := by
          rintro φ ψ i j rfl h
          exact heq_of_eq (Over.OverMorphism.ext h)
        have he : (Over.homMk (U := U.unop) (V := W) k.left (by
            exact (congrArg (_ ≫ ·) (Over.w b)).symm.trans
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ g) (Over.w k)).trans (Over.w φ)))) ≫ b) = φ :=
          Over.OverMorphism.ext (Over.w k)
        exact Sigma.ext he (aux _ _ _ _ he rfl)
      right_inv := by intro m; rfl }) (by intros; ext; rfl)) ?_
  ext U p
  exact Over.OverMorphism.ext (Over.w p.2)

/-- Under the equivalence of presheaves on the site over T with presheaves over the representable of T on the site over S, the subfunctor of invertible relative morphisms between algebraic spaces corresponds to that for the extended spaces. -/
theorem isomSubfunctor_relocalize_iso
    {B : BigFppfSite.{u}} {T S : _root_.AlgebraicGeometry.Scheme.{u}}
    {hT : B.Contains T} {hS : B.Contains S} (g : B.obj hT ⟶ B.obj hS)
    (F G : AlgebraicSpaces B T hT) :
    let Q := Over.mk (𝟙 (B.obj hT))
    let J₀ := Space.isomSubfunctor B T hT F.obj G.obj (yoneda.obj Q)
      (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
      F.property G.property (isAlgebraicSpace_yoneda B T hT Q)
    let Φ := spacesOverSmallerBaseFunctor B T S hT hS g
    let X := Φ.obj F
    let Y := Φ.obj G
    let J := Space.isomSubfunctor B S hS X.obj.left Y.obj.left (yoneda.obj (Over.mk g))
      X.obj.hom Y.obj.hom X.property Y.property (isAlgebraicSpace_yoneda B S hS (Over.mk g))
    Nonempty ((smallerBasePresheafEquivalence B T S hT hS g).functor.obj J₀.toFunctor ≅
      Over.mk (J.ι ≫ Space.relativeHomProjection B S hS X.obj.left Y.obj.left
        (yoneda.obj (Over.mk g)) X.obj.hom Y.obj.hom X.property Y.property
        (isAlgebraicSpace_yoneda B S hS (Over.mk g)))) := by
  intro Q J₀ Φ X Y J
  let E := smallerBasePresheafEquivalence B T S hT hS g
  let t : IsTerminal (yoneda.obj Q) := (Over.mkIdTerminal (X := B.obj hT)).isTerminalObj yoneda _
  let z := toYonedaId B T hT F.obj
  let x := toYonedaId B T hT G.obj
  let c := relativeHomSections B T hT F.obj G.obj (yoneda.obj Q) z x
    F.property G.property (isAlgebraicSpace_yoneda B T hT Q)
  let d := relativeHomSections B S hS X.obj.left Y.obj.left (yoneda.obj (Over.mk g))
    X.obj.hom Y.obj.hom X.property Y.property (isAlgebraicSpace_yoneda B S hS (Over.mk g))
  let f (W : BigFppfOver B S hS) (b : W ⟶ Over.mk g)
      (s : J₀.toFunctor.obj (Opposite.op (Over.mk b.left))) :
      J.toFunctor.obj (Opposite.op W) :=
    ⟨(d W).symm (sliceRelativePush E t (sliceRelativeYoneda g b) (c _ s.val)), by
      change (d W ((d W).symm _)).IsRelativeIso
      erw [Equiv.apply_symm_apply, sliceRelativePush_iso]
      exact s.property⟩
  have hf (W : BigFppfOver B S hS) (b : W ⟶ Over.mk g)
      (s : J₀.toFunctor.obj (Opposite.op (Over.mk b.left))) :
      d W (f W b s).val =
        sliceRelativePush E t (sliceRelativeYoneda g b) (c _ s.val) :=
    (d W).apply_symm_apply _
  have hb (W : BigFppfOver B S hS) (b : W ⟶ Over.mk g)
      (s : J₀.toFunctor.obj (Opposite.op (Over.mk b.left))) :
      yonedaEquiv (d W (f W b s).val).base = b := by
    rw [hf]
    change 𝟙 W ≫ b = b
    exact Category.id_comp _
  let φ : (E.functor.obj J₀.toFunctor).left ⟶ J.toFunctor :=
    { app := fun U => ↾fun p => f U.unop p.1 p.2
      naturality := by
        intro U V i
        let a := i.unop
        apply ConcreteCategory.hom_ext
        intro p
        obtain ⟨b,s⟩ := p
        let k : (Over.mk (a ≫ b).left : BigFppfOver B T hT) ⟶ Over.mk b.left :=
          Over.homMk a.left rfl
        apply Subtype.ext
        apply (d V.unop).injective
        change d _ (f _ (a ≫ b) (J₀.toFunctor.map k.op s)).val =
          d _ ((relativeHom B S hS _ _ _ X.obj.hom Y.obj.hom X.property Y.property
            (isAlgebraicSpace_yoneda B S hS (Over.mk g))).map a.op (f _ b s).val)
        rw [hf]
        have hc : c _ (J₀.toFunctor.map k.op s).val = (c _ s.val).restrict (yoneda.map k) :=
          relativeHomSections_map B T hT _ _ _ z x F.property G.property
            (isAlgebraicSpace_yoneda B T hT Q) k _
        dsimp only [d]
        erw [hc, relativeHomSections_map, hf U.unop b s]
        exact sliceRelativePush_restrict E t (sliceRelativeYoneda g b)
          (sliceRelativeYoneda g (a ≫ b)) (yoneda.map k) (yoneda.map a)
          (yoneda.map_comp a b) (by ext; rfl) _ }
  have hi (W : BigFppfOver B S hS) : Function.Bijective (φ.app (Opposite.op W)) := by
    constructor
    · rintro ⟨b,s⟩ ⟨b',s'⟩ h
      change f W b s = f W b' s' at h
      have eb : b = b' := by erw [← hb W b s, h, hb W b' s']
      subst b'
      have eh := congrArg (fun v => d W v.val) h
      erw [hf, hf] at eh
      have es : s = s' := Subtype.ext ((c _).injective
        ((sliceRelativePush_bijective E t (sliceRelativeYoneda g b)
          (z := z) (x := x)).1 (Subtype.ext eh)))
      subst s'
      rfl
    · intro v
      let q := d W v.val
      let b : W ⟶ Over.mk g := yonedaEquiv q.base
      have eq : q.base = yoneda.map b := by
        apply yonedaEquiv.injective
        change b = 𝟙 W ≫ b
        exact (Category.id_comp _).symm
      obtain ⟨p,hp⟩ := (sliceRelativePush_bijective E t (sliceRelativeYoneda g b)
        (z := z) (x := x)).2 ⟨q,eq⟩
      have he : sliceRelativePush E t (sliceRelativeYoneda g b) p = q :=
        congrArg Subtype.val hp
      let s : J₀.toFunctor.obj (Opposite.op (Over.mk b.left)) :=
        ⟨(c _).symm p, by
          change (c _ ((c _).symm p)).IsRelativeIso
          rw [Equiv.apply_symm_apply, ← sliceRelativePush_iso E t (sliceRelativeYoneda g b), he]
          exact v.property⟩
      refine ⟨⟨b,s⟩, ?_⟩
      change f W b s = v
      apply Subtype.ext
      apply (d W).injective
      rw [hf]
      dsimp only [s]
      rw [Equiv.apply_symm_apply]
      exact he
  letI : ∀ U, IsIso (φ.app U) := fun U => (CategoryTheory.isIso_iff_bijective _).2 (hi U.unop)
  letI : IsIso φ := NatIso.isIso_of_isIso_app _
  refine ⟨Over.isoMk (asIso φ) ?_⟩
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro p
  obtain ⟨b,s⟩ := p
  change (relativeHomProjection B S hS _ _ _ X.obj.hom Y.obj.hom X.property Y.property
    (isAlgebraicSpace_yoneda B S hS (Over.mk g))).app (Opposite.op U.unop)
      (f U.unop b s).val = b
  rw [relativeHomProjection_app]
  exact hb _ _ _


end HodgeAtoms.Stack
