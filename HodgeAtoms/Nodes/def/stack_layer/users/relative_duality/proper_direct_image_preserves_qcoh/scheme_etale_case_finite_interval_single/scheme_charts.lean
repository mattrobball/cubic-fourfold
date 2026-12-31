module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_hom_ext
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.hom_comp.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.AlgebraicGeometry.Pullbacks

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
universe u
attribute [local instance] CategoryTheory.uliftCategory

/-- Replace the four maps of a cartesian square by equal ones. -/
theorem isPullback_congr {C : Type*} [Category C] {P X Y Z : C} {f f' : P ⟶ X} {g g' : P ⟶ Y}
    {h h' : X ⟶ Z} {k k' : Y ⟶ Z} (H : IsPullback f g h k) (hf : f = f') (hg : g = g')
    (hh : h = h') (hk : k = k') : IsPullback f' g' h' k' := by
  subst hf hg hh hk
  exact H

/-- The space map of a morphism of the étale site of a scheme lies over the scheme. -/
theorem schemeEtaleHom_over {Y : Scheme.{u}}
    {A B : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor} (a : A ⟶ B) :
    a.φ.hom ≫ homOfStrongTrans B.v = homOfStrongTrans A.v := by
  ext C x
  exact ((homOfStrongTrans_app B.v C (a.φ.hom.app C x)).symm.trans
    (hom_eq (yoneda.obj Y) (a.α C x).hom).symm).trans (homOfStrongTrans_app A.v C x)

/-- A map of spaces over the scheme is a morphism of its étale site. -/
theorem exists_schemeEtaleHom {Y : Scheme.{u}}
    {A B : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor} (φ : A.V ⟶ B.V)
    (h : φ.hom ≫ homOfStrongTrans B.v = homOfStrongTrans A.v) : ∃ a : A ⟶ B, a.φ = φ := by
  have hsub : ∀ (C : Scheme.{u}ᵒᵖ) (M N : (schemeStack Y).toSchPseudofunctor.obj ⟨C⟩),
      Subsingleton (M ⟶ N) := fun C M N => inferInstanceAs
    (Subsingleton ((show ULift (Discrete _) from M).down ⟶ (show ULift (Discrete _) from N).down))
  have isoOf : ∀ {C : Scheme.{u}ᵒᵖ} {M N : (schemeStack Y).toSchPseudofunctor.obj ⟨C⟩},
      pt (yoneda.obj Y) M = pt (yoneda.obj Y) N → (M ≅ N) :=
    fun h => ⟨homOfEq _ h, homOfEq _ h.symm, (hsub _ _ _).elim _ _, (hsub _ _ _).elim _ _⟩
  exact ⟨EtaleSiteHom.ofComponents (U := A) (V := B) φ (fun C x => isoOf (by
      have h1 : pt (yoneda.obj Y) ((A.v.app ⟨C⟩).toFunctor.obj (ULift.up (Discrete.mk x))) =
          (homOfStrongTrans A.v).app C x := homOfStrongTrans_app A.v C x
      have h2 : pt (yoneda.obj Y) ((B.v.app ⟨C⟩).toFunctor.obj
          (ULift.up (Discrete.mk (φ.hom.app C x)))) =
          (homOfStrongTrans B.v).app C (φ.hom.app C x) := homOfStrongTrans_app B.v C _
      exact h1.trans ((ConcreteCategory.congr_hom (NatTrans.congr_app h C) x).symm.trans h2.symm)))
    (fun _ _ => (hsub _ _ _).elim _ _), rfl⟩

/-- A square of spaces cartesian over the scheme is a product in its étale site. -/
theorem schemeEtale_isProduct {Y : Scheme.{u}}
    {Z A B : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor} (a : Z ⟶ A) (b : Z ⟶ B)
    (h : IsPullback a.φ.hom b.φ.hom (homOfStrongTrans A.v) (homOfStrongTrans B.v)) :
    Nonempty (IsLimit (BinaryFan.mk a b)) := by
  have hl : ∀ {T : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor}
      (f : T ⟶ A) (g : T ⟶ B), ∃ l : T ⟶ Z, l ≫ a = f ∧ l ≫ b = g := by
    intro T f g
    have w : f.φ.hom ≫ homOfStrongTrans A.v = g.φ.hom ≫ homOfStrongTrans B.v :=
      (schemeEtaleHom_over f).trans (schemeEtaleHom_over g).symm
    obtain ⟨l, hφ⟩ := exists_schemeEtaleHom (A := T) (B := Z) ⟨h.lift _ _ w⟩ (by
      rw [← schemeEtaleHom_over a, ← schemeEtaleHom_over f]
      exact h.lift_fst_assoc _ _ w _)
    refine ⟨l, schemeEtaleHom_ext Y _ _ ?_, schemeEtaleHom_ext Y _ _ ?_⟩
    · change l.φ ≫ a.φ = f.φ
      rw [hφ]
      exact ObjectProperty.hom_ext _ (h.lift_fst _ _ w)
    · change l.φ ≫ b.φ = g.φ
      rw [hφ]
      exact ObjectProperty.hom_ext _ (h.lift_snd _ _ w)
  choose l hl1 hl2 using @hl
  refine ⟨BinaryFan.IsLimit.mk _ (fun f g => l f g) (fun f g => hl1 f g) (fun f g => hl2 f g)
    (fun f g m hm1 hm2 => schemeEtaleHom_ext Y _ _ (ObjectProperty.hom_ext _ (h.hom_ext ?_ ?_)))⟩
  · exact congrArg (fun k => k.φ.hom) (hm1.trans (hl1 f g).symm)
  · exact congrArg (fun k => k.φ.hom) (hm2.trans (hl2 f g).symm)

/-- Section pairs along a map of scheme stacks are commutative squares of space maps. -/
theorem schemeSectionPair_iff {Y T : Scheme.{u}} (g : Y ⟶ T)
    (V : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor)
    (Z : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor) (a : Z.V ⟶ V.V) :
    let P := sectionPairPresheaf (schemeStackMap g) V
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y)
    (∀ q : P.obj (op Z), q.1.hom ≫ homOfStrongTrans V.v = homOfStrongTrans Z.v ≫ yoneda.map g) ∧
    (a.hom ≫ homOfStrongTrans V.v = homOfStrongTrans Z.v ≫ yoneda.map g →
      ∃! q : P.obj (op Z), q.1 = a) := by
  intro P
  constructor
  · intro q
    ext C x
    exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) (X := C)
      ((q.2.hom.as.app ⟨C⟩).toNatTrans.app (ULift.up (Discrete.mk x)))
  · intro ha
    have ht (C : Scheme.{u}ᵒᵖ) (x : Z.V.obj.obj C) :
        (homOfStrongTrans V.v).app C (a.hom.app C x) =
          (yoneda.map g).app C ((homOfStrongTrans Z.v).app C x) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app ha C) x
    refine ⟨⟨a, Pseudofunctor.StrongTrans.isoMk (fun C => Cat.Hom.isoMk
      (NatIso.ofComponents (fun x => Pseudofunctor.ofPresheaf.isoMk (P := yoneda.obj T)
        (X := C.as) (ht C.as x.down.as)) (fun _ =>
          (Pseudofunctor.isDiscrete_ofPresheaf_obj.{u + 1} (yoneda.obj T) C).subsingleton _ _
            |>.elim _ _)))
      (by intro C C' k; ext; exact
        (Pseudofunctor.isDiscrete_ofPresheaf_obj.{u + 1} (yoneda.obj T) C').subsingleton _ _
            |>.elim _ _)⟩, rfl, ?_⟩
    rintro ⟨b, η⟩ hb
    change b = a at hb
    subst b
    refine Sigma.ext rfl (heq_of_eq ?_)
    ext C x
    exact (Pseudofunctor.isDiscrete_ofPresheaf_obj.{u + 1} (yoneda.obj T) C).subsingleton _ _
      |>.elim _ _

/-- A section pair whose square of space maps is cartesian represents the section pairs. -/
theorem schemeSectionPair_cartesian {Y T : Scheme.{u}} (g : Y ⟶ T)
    (V : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor)
    (s : (sectionPairPresheaf (schemeStackMap g) V
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y)).obj (op U))
    (h : IsPullback s.1.hom (homOfStrongTrans U.v) (homOfStrongTrans V.v) (yoneda.map g)) :
    ∀ W : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor,
      Function.Bijective (fun a : W ⟶ U => (sectionPairPresheaf (schemeStackMap g) V
        (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y)).map a.op s) := by
  intro W
  have hfst : ∀ a : W ⟶ U, ((sectionPairPresheaf (schemeStackMap g) V
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y)).map a.op s).1 =
        a.φ ≫ s.1 := fun _ => rfl
  constructor
  · intro a b hab
    refine schemeEtaleHom_ext Y _ _ (ObjectProperty.hom_ext _ (h.hom_ext ?_
      ((schemeEtaleHom_over a).trans (schemeEtaleHom_over b).symm)))
    exact congrArg InducedCategory.Hom.hom ((hfst a).symm.trans ((congrArg Sigma.fst hab).trans (hfst b)))
  · intro q
    have hq := (schemeSectionPair_iff g V W q.1).1 q
    obtain ⟨a, ha⟩ := exists_schemeEtaleHom (A := W) (B := U) ⟨h.lift _ _ hq⟩ (h.lift_snd _ _ hq)
    refine ⟨a, ((schemeSectionPair_iff g V W q.1).2 hq).unique ?_ rfl⟩
    rw [hfst, ha]
    exact ObjectProperty.hom_ext _ (h.lift_fst _ _ hq)

/-- The explicit chart of the direct image: `Y ×_T S` with its two projections. -/
theorem exists_schemeSectionPair_pullback {Y T S : Scheme.{u}} (g : Y ⟶ T) (e : S ⟶ T) [Etale e] :
    ∃ s : (sectionPairPresheaf (schemeStackMap g) (schemeEtaleObj T e)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y)).obj
        (op (schemeEtaleObj Y (Limits.pullback.fst g e))),
      s.1 = AlgSpace.ofScheme.map (Limits.pullback.snd g e) ∧
      ∀ W : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor,
        Function.Bijective (fun a : W ⟶ schemeEtaleObj Y (Limits.pullback.fst g e) =>
          (sectionPairPresheaf (schemeStackMap g) (schemeEtaleObj T e)
            (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y)).map a.op s) := by
  have hv : ∀ {A B : Scheme.{u}} (w : A ⟶ B) [Etale w],
      homOfStrongTrans (schemeEtaleObj B w).v = yoneda.map w := by
    intro A B w _
    ext C x
    exact homOfStrongTrans_app (schemeEtaleObj B w).v C x
  have hpb : IsPullback (yoneda.map (Limits.pullback.snd g e))
      (homOfStrongTrans (schemeEtaleObj Y (Limits.pullback.fst g e)).v)
      (homOfStrongTrans (schemeEtaleObj T e).v) (yoneda.map g) := by
    exact isPullback_congr ((IsPullback.of_hasPullback g e).flip.map yoneda) rfl (hv _).symm
      (hv _).symm rfl
  obtain ⟨s, hs, -⟩ := (schemeSectionPair_iff g (schemeEtaleObj T e)
    (schemeEtaleObj Y (Limits.pullback.fst g e))
      (AlgSpace.ofScheme.map (Limits.pullback.snd g e))).2 hpb.w
  exact ⟨s, hs, schemeSectionPair_cartesian g _ _ s (isPullback_congr hpb
    (congrArg InducedCategory.Hom.hom hs).symm rfl rfl rfl)⟩

/-- The product of the charts `W` and `Y ×_T S` of the étale site of `Y` is the chart
`W ×_T S`, with its two projections. -/
theorem exists_schemeEtaleObj_prod_iso {Y T S W : Scheme.{u}}
    (g : Y ⟶ T) (e : S ⟶ T) [Etale e] (w : W ⟶ Y) [Etale w]
    [HasBinaryProducts (AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor)] :
    ∃ (i : schemeEtaleObj Y (Limits.pullback.fst (w ≫ g) e ≫ w) ≅
        schemeEtaleObj Y w ⨯ schemeEtaleObj Y (Limits.pullback.fst g e))
      (q : Limits.pullback (w ≫ g) e ⟶ Limits.pullback g e),
      (i.hom ≫ prod.fst).φ = AlgSpace.ofScheme.map (Limits.pullback.fst (w ≫ g) e) ∧
      (i.hom ≫ prod.snd).φ = AlgSpace.ofScheme.map q ∧
      q ≫ Limits.pullback.fst g e = Limits.pullback.fst (w ≫ g) e ≫ w ∧
      q ≫ Limits.pullback.snd g e = Limits.pullback.snd (w ≫ g) e := by
  have hv : ∀ {A B : Scheme.{u}} (w : A ⟶ B) [Etale w],
      homOfStrongTrans (schemeEtaleObj B w).v = yoneda.map w := by
    intro A B w _
    ext C x
    exact homOfStrongTrans_app (schemeEtaleObj B w).v C x
  let A := Limits.pullback (w ≫ g) e
  let q : A ⟶ Limits.pullback g e :=
    Limits.pullback.lift (Limits.pullback.fst (w ≫ g) e ≫ w) (Limits.pullback.snd (w ≫ g) e)
      (by rw [Category.assoc, Limits.pullback.condition])
  have hq1 : q ≫ Limits.pullback.fst g e = Limits.pullback.fst (w ≫ g) e ≫ w :=
    Limits.pullback.lift_fst _ _ _
  have hq2 : q ≫ Limits.pullback.snd g e = Limits.pullback.snd (w ≫ g) e :=
    Limits.pullback.lift_snd _ _ _
  have hsq : IsPullback (Limits.pullback.fst (w ≫ g) e) q w (Limits.pullback.fst g e) := by
    refine (IsPullback.of_right (h₁₂ := Limits.pullback.snd g e) (v₁₃ := e) (h₂₂ := g) ?_ hq1
      (IsPullback.of_hasPullback g e).flip).flip
    rw [hq2]
    exact (IsPullback.of_hasPullback (w ≫ g) e).flip
  let Z := schemeEtaleObj Y (Limits.pullback.fst (w ≫ g) e ≫ w)
  obtain ⟨a, ha⟩ := exists_schemeEtaleHom (A := Z) (B := schemeEtaleObj Y w)
    (AlgSpace.ofScheme.map (Limits.pullback.fst (w ≫ g) e)) (by
      rw [hv, hv]; exact (yoneda.map_comp _ _).symm)
  obtain ⟨b, hb⟩ := exists_schemeEtaleHom (A := Z)
    (B := schemeEtaleObj Y (Limits.pullback.fst g e)) (AlgSpace.ofScheme.map q)
    ((congrArg (fun k => yoneda.map q ≫ k) (hv (Limits.pullback.fst g e))).trans
      (((yoneda.map_comp _ _).symm.trans (congrArg yoneda.map hsq.w.symm)).trans (hv _).symm))
  obtain ⟨hlim⟩ := schemeEtale_isProduct a b (by
    rw [ha, hb, hv, hv]; exact hsq.map yoneda)
  let i : Z ≅ schemeEtaleObj Y w ⨯ schemeEtaleObj Y (Limits.pullback.fst g e) :=
    hlim.conePointUniqueUpToIso
      (limit.isLimit (pair (schemeEtaleObj Y w) (schemeEtaleObj Y (Limits.pullback.fst g e))))
  have h1 : i.hom ≫ prod.fst = a :=
    IsLimit.conePointUniqueUpToIso_hom_comp hlim (limit.isLimit (pair (schemeEtaleObj Y w)
      (schemeEtaleObj Y (Limits.pullback.fst g e)))) ⟨WalkingPair.left⟩
  have h2 : i.hom ≫ prod.snd = b :=
    IsLimit.conePointUniqueUpToIso_hom_comp hlim (limit.isLimit (pair (schemeEtaleObj Y w)
      (schemeEtaleObj Y (Limits.pullback.fst g e)))) ⟨WalkingPair.right⟩
  exact ⟨i, q, (congrArg EtaleSiteHom.φ h1).trans ha, (congrArg EtaleSiteHom.φ h2).trans hb,
    hq1, hq2⟩

/-- Being an affine étale object is invariant under isomorphism in the étale site. -/
theorem isAffineEtaleObject_of_iso {X : StackInGroupoids.{u}}
    {U V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (i : U ≅ V)
    (h : IsAffineEtaleObject U) : IsAffineEtaleObject V := by
  obtain ⟨A, hA, ⟨eA⟩⟩ := (isAffineEtaleObject_iff U).mp h
  let j : V.V ≅ U.V :=
    { hom := i.inv.φ
      inv := i.hom.φ
      hom_inv_id := congrArg EtaleSiteHom.φ i.inv_hom_id
      inv_hom_id := congrArg EtaleSiteHom.φ i.hom_inv_id }
  exact (isAffineEtaleObject_iff V).mpr ⟨A, hA, ⟨j ≪≫ eA⟩⟩

/-- The product of two affine scheme charts is affine: it is `W ×_T S`. -/
theorem schemeEtaleObj_prod_affine {Y T S W : Scheme.{u}} [IsAffine T] [IsAffine S] [IsAffine W]
    (g : Y ⟶ T) (e : S ⟶ T) [Etale e] (w : W ⟶ Y) [Etale w]
    [HasBinaryProducts (AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor)] :
    IsAffineEtaleObject (schemeEtaleObj Y w ⨯ schemeEtaleObj Y (Limits.pullback.fst g e)) := by
  obtain ⟨i, -⟩ := exists_schemeEtaleObj_prod_iso g e w
  exact isAffineEtaleObject_of_iso i ((isAffineEtaleObject_iff _).mpr
    ⟨Limits.pullback (w ≫ g) e, inferInstance, ⟨Iso.refl _⟩⟩)

end HodgeAtoms.Stack
