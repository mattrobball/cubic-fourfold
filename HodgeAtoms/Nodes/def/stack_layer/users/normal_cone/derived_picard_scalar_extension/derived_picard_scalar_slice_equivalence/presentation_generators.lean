module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.scalar_generators
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.coherent_scalar_picard_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.local_ext
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.app_equivalence

public section

set_option linter.style.haveILetI false

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {O : Sheaf J RingCat.{w}}

/-- Two chosen contracted sections correspond under the tensor product of two morphisms. -/
theorem quotientPicardSection_tensorHom (A B : Sheaf J AddCommGrpCat.{w}) (δ : A ⟶ B)
    (U : C) :
    letI : MonoidalCategory (sliceQuotientObjects J A B δ U) :=
      Classical.choose (abelianQuotientStack_picardStructure J A B δ) U
    ∀ {x x' y y' : sliceQuotientObjects J A B δ U} (f : x ⟶ x') (g : y ⟶ y') (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (f ⊗ₘ g).toIso.hom.hom.hom.app (op W) (quotientPicardSection J A B δ U x y W p q) =
        quotientPicardSection J A B δ U x' y' W (f.toIso.hom.hom.hom.app (op W) p)
          (g.toIso.hom.hom.hom.app (op W) q) :=
  fun f g W p q => ((quotientPicardSection_spec J A B δ).1 U).2.2.2.2.2.2.2.2 f g W p q

/-- A morphism out of the image of a tensor product under a faithful monoidal functor is
determined after the tensorator. -/
private theorem hom_ext_μ {M N : Type*} [Category* M] [MonoidalCategory M] [Category* N]
    [MonoidalCategory N] (F : M ⥤ N) (hF : F.Monoidal) (hE : F.IsEquivalence) {x y z : M}
    {f g : x ⊗ y ⟶ z}
    (h : @Functor.LaxMonoidal.μ _ _ _ _ _ _ F hF.toLaxMonoidal x y ≫ F.map f =
      @Functor.LaxMonoidal.μ _ _ _ _ _ _ F hF.toLaxMonoidal x y ≫ F.map g) : f = g := by
  letI := hF
  exact F.map_injective ((cancel_epi (Functor.LaxMonoidal.μ F x y)).1 h)

variable (d : Arrow (SheafOfModules.{w} O))
    (H : PicardStackDiagram (Grothendieck (scalarMonoids O.obj)))
    (h : H.Transition)
    (η : (H.reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom
      (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj d))
      (PicardStackDiagram.reindexTransition
        (multiplicativeScalarRestrictionSection O.obj).toFunctor h)
      (quotientPicardRestriction J ((SheafOfModules.toSheaf O).mapArrow.obj d)))
    (σ : ∀ (U : C) (s : O.obj.obj (op U)),
      (H.diagram.map ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
        (show (SingleObj.star (O.obj.obj (op U))) ⟶ SingleObj.star (O.obj.obj (op U)) from
          s)).toLoc).toFunctor ⋙ (η.toStrongTrans.app ⟨op U⟩).toFunctor ≅
        (η.toStrongTrans.app ⟨op U⟩).toFunctor ⋙ moduleScalar d.hom U s)

/-- The unit, product, restriction and tensor laws of scalar comparison isomorphisms of a
presentation, evaluated on the canonical local generators. -/
abbrev ScalarPresentationLaws : Prop :=
    let k := (multiplicativeScalarRestrictionSection O.obj).toFunctor
    let a (U : C) (s : O.obj.obj (op U)) : k.obj (op U) ⟶ k.obj (op U) :=
      (Grothendieck.ι (scalarMonoids O.obj) (op U)).map
        (show (SingleObj.star (O.obj.obj (op U))) ⟶ SingleObj.star (O.obj.obj (op U)) from s)
    let A (U : C) (s : O.obj.obj (op U)) := (H.diagram.map (a U s).toLoc).toFunctor
    let φ (U : C) := (η.toStrongTrans.app ⟨op U⟩).toFunctor
      let gen (U : C) (s : O.obj.obj (op U)) (x : H.diagram.obj ⟨k.obj (op U)⟩)
          (W : Over U) (p : ((φ U).obj x).torsor.sheaf.obj.obj (op W)) :=
        ((σ U s).inv.app x).toIso.hom.hom.hom.app (op W)
          (moduleScalarGen d.hom U s ((φ U).obj x) W p)
      (∀ U, ∃ e : a U 1 = 𝟙 _,
        let c : A U 1 ≅ 𝟭 _ :=
          eqToIso (congrArg (fun (z : k.obj (op U) ⟶ k.obj (op U)) =>
            (H.diagram.map z.toLoc).toFunctor) e) ≪≫
          Cat.Hom.toNatIso (H.diagram.mapId ⟨k.obj (op U)⟩)
        ∀ x W p, ((φ U).map (c.hom.app x)).toIso.hom.hom.hom.app (op W) (gen U 1 x W p) = p) ∧
      (∀ (U : C) (s t : O.obj.obj (op U)), ∃ e : a U (s * t) = a U t ≫ a U s,
        let c : A U (s * t) ≅ A U t ⋙ A U s :=
          eqToIso (congrArg (fun (z : k.obj (op U) ⟶ k.obj (op U)) =>
            (H.diagram.map z.toLoc).toFunctor) e) ≪≫
          Cat.Hom.toNatIso (H.diagram.mapComp (a U t).toLoc (a U s).toLoc)
        ∀ x W p, ((φ U).map (c.hom.app x)).toIso.hom.hom.hom.app (op W) (gen U (s*t) x W p) =
          gen U s ((A U t).obj x) W (gen U t x W p)) ∧
      (∀ {U V : C} (f : V ⟶ U) (s : O.obj.obj (op U)),
        let r := k.map f.op
        let t := O.obj.map f.op s
        let R := (H.diagram.map r.toLoc).toFunctor
        let res := (η.toStrongTrans.naturality f.op.toLoc).inv.toNatTrans
        ∃ e : a U s ≫ r = r ≫ a V t,
          let c : A U s ⋙ R ≅ R ⋙ A V t := (Cat.Hom.toNatIso (H.diagram.mapComp (a U s).toLoc r.toLoc)).symm ≪≫
            eqToIso (congrArg (fun (z : k.obj (op U) ⟶ k.obj (op V)) =>
              (H.diagram.map z.toLoc).toFunctor) e) ≪≫
            Cat.Hom.toNatIso (H.diagram.mapComp r.toLoc (a V t).toLoc)
          ∀ (x : H.diagram.obj ⟨k.obj (op U)⟩) (W : Over V)
            (p : ((φ U).obj x).torsor.sheaf.obj.obj (op ((Over.map f).obj W))),
            ((φ V).map (c.hom.app x)).toIso.hom.hom.hom.app (op W)
              ((res.app ((A U s).obj x)).toIso.hom.hom.hom.app (op W)
                (gen U s x ((Over.map f).obj W) p)) =
            gen V t (R.obj x) W ((res.app x).toIso.hom.hom.hom.app (op W) p)) ∧
      ∀ (U : C) (s : O.obj.obj (op U)),
        let d' := (SheafOfModules.toSheaf O).mapArrow.obj d
        letI := H.monoidal ⟨k.obj (op U)⟩
        letI : (A U s).Monoidal := h (a U s).toLoc
        let add (x y : H.diagram.obj ⟨k.obj (op U)⟩) (W : Over U)
            (p : ((φ U).obj x).torsor.sheaf.obj.obj (op W))
            (q : ((φ U).obj y).torsor.sheaf.obj.obj (op W)) :=
          (@Functor.LaxMonoidal.μ _ _ _ _ _ _ (φ U)
            (η.braided ⟨op U⟩).toMonoidal.toLaxMonoidal x y).toIso.hom.hom.hom.app (op W)
            (quotientPicardSection J d'.left d'.right d'.hom U
              ((φ U).obj x) ((φ U).obj y) W p q)
        ∀ x y W p q,
          ((φ U).map (Functor.LaxMonoidal.μ (A U s) x y)).toIso.hom.hom.hom.app (op W)
            (add ((A U s).obj x) ((A U s).obj y) W (gen U s x W p) (gen U s y W q)) =
          gen U s (x ⊗ y) W (add x y W p q)

/-- The generator system of a presentation: the sections of an object are the sections of the
torsor of its image, and the generators are the classes of the sections of that torsor. -/
noncomputable abbrev presentationGenerators (hσ : ScalarPresentationLaws d H h η σ) :
    ScalarGenerators O.obj (fun b => Over b.unop) (fun g W => (Over.map g.unop).obj W) H h where
  sec b W x := ((η.toStrongTrans.app ⟨b⟩).toFunctor.obj x).torsor.sheaf.obj.obj (op W)
  map {b W _ _} f p := ((η.toStrongTrans.app ⟨b⟩).toFunctor.map f).toIso.hom.hom.hom.app (op W) p
  map_comp {b W _ _ _} f g p := by
    exact congrArg (fun k => k.toIso.hom.hom.hom.app (op W) p)
      ((η.toStrongTrans.app ⟨b⟩).toFunctor.map_comp f g)
  gen b s W x p := ((σ b.unop s).inv.app x).toIso.hom.hom.hom.app (op W)
    (moduleScalarGen d.hom b.unop s ((η.toStrongTrans.app ⟨b⟩).toFunctor.obj x) W p)
  map_gen b s W x y f p := by
    have hn := congrArg (fun k => k.toIso.hom.hom.hom.app (op W)
      (moduleScalarGen d.hom b.unop s ((η.toStrongTrans.app ⟨b⟩).toFunctor.obj x) W p))
      ((σ b.unop s).inv.naturality f)
    exact hn.symm.trans (congrArg (((σ b.unop s).inv.app y).toIso.hom.hom.hom.app (op W))
      (moduleScalar_map_gen d.hom b.unop s ((η.toStrongTrans.app ⟨b⟩).toFunctor.map f) W p))
  gen_one b s hs e W x p := by
    subst hs
    obtain ⟨e', h'⟩ := hσ.1 b.unop
    have h'' := h' x W p
    simp only [Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app] at h''
    exact h''
  gen_mul b s t u hu e W x p := by
    subst hu
    obtain ⟨e', h'⟩ := hσ.2.1 b.unop s t
    have h'' := h' x W p
    simp only [Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app] at h''
    exact h''
  res {b c} g W x p :=
    ((η.toStrongTrans.naturality g.toLoc).inv.toNatTrans.app x).toIso.hom.hom.hom.app (op W) p
  map_res {b c} g W x y f p := by
    exact (congrArg (fun k => k.toIso.hom.hom.hom.app (op W) p)
      ((η.toStrongTrans.naturality g.toLoc).inv.toNatTrans.naturality f)).symm
  gen_res {b c} g s t ht e W x p := by
    subst ht
    obtain ⟨e', h'⟩ := hσ.2.2.1 g.unop s
    have he := eqToHom_app (congrArg (fun k : (multiplicativeScalarRestrictionSection
        O.obj).toFunctor.obj b ⟶ (multiplicativeScalarRestrictionSection O.obj).toFunctor.obj c =>
      (H.diagram.map k.toLoc).toFunctor) e) x
    exact (congrArg (fun k => ((η.toStrongTrans.app ⟨c⟩).toFunctor.map
      ((H.diagram.mapComp _ _).inv.toNatTrans.app x ≫ k ≫
        (H.diagram.mapComp _ _).hom.toNatTrans.app x)).toIso.hom.hom.hom.app (op W) _)
      he).symm.trans (h' x W p)
  ten {b W x y} p q :=
    (@Functor.LaxMonoidal.μ _ _ _ _ _ _ (η.toStrongTrans.app ⟨b⟩).toFunctor
      (η.braided ⟨b⟩).toMonoidal.toLaxMonoidal x y).toIso.hom.hom.hom.app (op W)
      (quotientPicardSection J ((SheafOfModules.toSheaf O).mapArrow.obj d).left
        ((SheafOfModules.toSheaf O).mapArrow.obj d).right
        ((SheafOfModules.toSheaf O).mapArrow.obj d).hom b.unop
        ((η.toStrongTrans.app ⟨b⟩).toFunctor.obj x)
        ((η.toStrongTrans.app ⟨b⟩).toFunctor.obj y) W p q)
  map_ten {b W x x' y y'} f g p q := by
    have hn := congrArg (fun k => k.toIso.hom.hom.hom.app (op W)
      (quotientPicardSection J ((SheafOfModules.toSheaf O).mapArrow.obj d).left
        ((SheafOfModules.toSheaf O).mapArrow.obj d).right
        ((SheafOfModules.toSheaf O).mapArrow.obj d).hom b.unop
        ((η.toStrongTrans.app ⟨b⟩).toFunctor.obj x)
        ((η.toStrongTrans.app ⟨b⟩).toFunctor.obj y) W p q))
      (@Functor.LaxMonoidal.μ_natural _ _
        ((H.reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).monoidal ⟨b⟩) _ _
        ((PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj d)).monoidal ⟨b⟩) (η.toStrongTrans.app ⟨b⟩).toFunctor
        (η.braided ⟨b⟩).toMonoidal.toLaxMonoidal x x' y y' f g)
    refine hn.symm.trans ?_
    exact congrArg ((@Functor.LaxMonoidal.μ _ _ _ _ _ _ (η.toStrongTrans.app ⟨b⟩).toFunctor
        (η.braided ⟨b⟩).toMonoidal.toLaxMonoidal x' y').toIso.hom.hom.hom.app (op W))
      (quotientPicardSection_tensorHom _ _ _ b.unop ((η.toStrongTrans.app ⟨b⟩).toFunctor.map f)
        ((η.toStrongTrans.app ⟨b⟩).toFunctor.map g) W p q)
  gen_ten b s W x y p q := hσ.2.2.2 b.unop s x y W p q


variable {d H h η σ} (hσ : ScalarPresentationLaws d H h η σ)

/-- Restriction of sections along a pure restriction arrow is surjective. -/
theorem presentationGenerators_res_surjective {b c : Cᵒᵖ} (g : b ⟶ c) (W : Over c.unop)
    (x : H.diagram.obj ⟨(multiplicativeScalarRestrictionSection O.obj).toFunctor.obj b⟩) :
    Function.Surjective ((presentationGenerators d H h η σ hσ).res g (j := W) x) := by
  intro p
  refine ⟨((η.toStrongTrans.naturality g.toLoc).hom.toNatTrans.app x).toIso.hom.hom.hom.app
    (op W) p, ?_⟩
  have hc : (η.toStrongTrans.naturality g.toLoc).hom.toNatTrans.app x ≫
      (η.toStrongTrans.naturality g.toLoc).inv.toNatTrans.app x = 𝟙 _ :=
    (Cat.Hom.toNatIso (η.toStrongTrans.naturality g.toLoc)).hom_inv_id_app x
  exact congrArg (fun k => k.toIso.hom.hom.hom.app (op W) p) hc

/-- Two morphisms between objects of a scalar presentation agree when they agree on a family of
sections of the source which exist locally. -/
theorem presentationGenerators_hom_ext (hη : PicardStackDiagram.IsEquivalence η) {b : Cᵒᵖ}
    {z y : H.diagram.obj ⟨(multiplicativeScalarRestrictionSection O.obj).toFunctor.obj b⟩}
    (T : Over b.unop → Type*)
    (hT : ∀ X : Over b.unop, ∃ S ∈ (J.over b.unop) X,
      ∀ (Z : Over b.unop) (k : Z ⟶ X), S k → Nonempty (T Z))
    (G : ∀ W : Over b.unop, T W → (presentationGenerators d H h η σ hσ).sec b W z)
    (f g : z ⟶ y)
    (htest : ∀ (W : Over b.unop) (p : T W),
      (presentationGenerators d H h η σ hσ).map f (G W p) =
        (presentationGenerators d H h η σ hσ).map g (G W p)) : f = g := by
  have hE : (η.toStrongTrans.app ⟨b⟩).toFunctor.IsEquivalence := hη.app_isEquivalence ⟨b⟩
  exact (η.toStrongTrans.app ⟨b⟩).toFunctor.map_injective
    (sliceQuotient_hom_ext_of_local J _ _ _ b.unop T hT G htest)

/-- Two morphisms out of a tensor product in a scalar presentation agree when they agree on the
sections attached to two families of sections which exist locally. -/
theorem presentationGenerators_tensor_ext (hη : PicardStackDiagram.IsEquivalence η) {b : Cᵒᵖ} :
    letI := H.monoidal ⟨(multiplicativeScalarRestrictionSection O.obj).toFunctor.obj b⟩
    ∀ {x y z : H.diagram.obj ⟨(multiplicativeScalarRestrictionSection O.obj).toFunctor.obj b⟩}
      (T T' : Over b.unop → Type*)
      (_ : ∀ X : Over b.unop, ∃ S ∈ (J.over b.unop) X,
        ∀ (Z : Over b.unop) (k : Z ⟶ X), S k → Nonempty (T Z))
      (_ : ∀ X : Over b.unop, ∃ S ∈ (J.over b.unop) X,
        ∀ (Z : Over b.unop) (k : Z ⟶ X), S k → Nonempty (T' Z))
      (G : ∀ W : Over b.unop, T W → (presentationGenerators d H h η σ hσ).sec b W x)
      (G' : ∀ W : Over b.unop, T' W → (presentationGenerators d H h η σ hσ).sec b W y)
      (f g : x ⊗ y ⟶ z),
      (∀ (W : Over b.unop) (p : T W) (q : T' W),
        (presentationGenerators d H h η σ hσ).map f
            ((presentationGenerators d H h η σ hσ).ten (G W p) (G' W q)) =
          (presentationGenerators d H h η σ hσ).map g
            ((presentationGenerators d H h η σ hσ).ten (G W p) (G' W q))) → f = g := by
  have hE : (η.toStrongTrans.app ⟨b⟩).toFunctor.IsEquivalence := hη.app_isEquivalence ⟨b⟩
  intro x y z T T' hT hT' G G' f g htest
  exact @hom_ext_μ _ _ _
    ((H.reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).monoidal ⟨b⟩) _
    ((PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj d)).monoidal ⟨b⟩) (η.toStrongTrans.app ⟨b⟩).toFunctor (η.braided ⟨b⟩).toMonoidal hE _ _ _ _ _
    (sliceQuotient_tensor_ext_of_local J _ _ _ b.unop T T' hT hT' G G' htest)

end HodgeAtoms.Stack
