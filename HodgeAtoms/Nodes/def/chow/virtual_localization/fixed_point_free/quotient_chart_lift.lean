module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_labelled_charts
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_square
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_stage_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap_comp_projection
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_descent
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.comp_triangle.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open StacksBridge HodgeAtoms.Nodes.«def».stack_layer.slice_extension
universe u

/-- An object of a category equivalent to the total category of `H` lying over `P` is the image of
an object over any `u` isomorphic to its base, by an isomorphism with prescribed base. -/
theorem exists_total_iso_of_base_iso {B M : Type*} [Category* B] [Category* M]
    {H : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat} (E : Pseudofunctor.CoGrothendieck H ≌ M) (P : M ⥤ B)
    (hE : E.functor ⋙ P = Pseudofunctor.CoGrothendieck.forget H) (y : M) (u : B)
    (β : u ≅ P.obj y) :
    ∃ (a : H.obj ⟨op u⟩) (e : E.functor.obj ⟨u, a⟩ ≅ y),
      P.map e.hom = eqToHom (Functor.congr_obj hE ⟨u, a⟩) ≫ β.hom := by
  let x := E.inverse.obj y
  let b0 : u ≅ x.base :=
    β ≪≫ P.mapIso (E.counitIso.app y).symm ≪≫ eqToIso (Functor.congr_obj hE x)
  let β0 : u ⟶ x.base := b0.hom
  have : IsIso β0 := b0.isIso_hom
  let l : (⟨u, (H.map β0.op.toLoc).toFunctor.obj x.fiber⟩ : Pseudofunctor.CoGrothendieck H) ⟶ x :=
    Pseudofunctor.CoGrothendieck.cartesianLift x.fiber β0
  have hl : IsIso l := by
    have : (Pseudofunctor.CoGrothendieck.forget H).IsStronglyCartesian β0 l :=
      Pseudofunctor.CoGrothendieck.isStronglyCartesian_homCartesianLift x.fiber β0
    exact Functor.IsStronglyCartesian.isIso_of_base_isIso
      (Pseudofunctor.CoGrothendieck.forget H) β0 l
  refine ⟨(H.map β0.op.toLoc).toFunctor.obj x.fiber,
    E.functor.mapIso (asIso l) ≪≫ E.counitIso.app y, ?_⟩
  have h1 : P.map (E.functor.map l) = eqToHom (Functor.congr_obj hE _) ≫ β0 ≫
      eqToHom (Functor.congr_obj hE x).symm := Functor.congr_hom hE l
  have h2 : P.map (E.counitIso.app y).inv ≫ P.map (E.counitIso.app y).hom = 𝟙 _ := by
    rw [← P.map_comp, Iso.inv_hom_id, P.map_id]
  have h3 : β0 ≫ eqToHom (Functor.congr_obj hE x).symm ≫ P.map (E.counitIso.app y).hom =
      β.hom := by
    have h4 : eqToHom (Functor.congr_obj hE x) ≫ eqToHom (Functor.congr_obj hE x).symm ≫
        P.map (E.counitIso.app y).hom = P.map (E.counitIso.app y).hom := by
      rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    refine (Category.assoc _ _ _).trans ((congrArg (β.hom ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (P.map (E.counitIso.app y).inv ≫ ·) h4).trans h2))).trans (Category.comp_id _))
  refine (P.map_comp _ _).trans ((congrArg (· ≫ P.map (E.counitIso.app y).hom) h1).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (eqToHom (Functor.congr_obj hE _) ≫ ·) ?_)
  exact (Category.assoc _ _ _).trans h3

/-- An object of a category equivalent to the total category of a slice pseudofunctor `H` over an
`S`-scheme isomorphic to `u` is the value of a point of `H` over `u`, with the isomorphism
prescribed on the base. -/
theorem exists_quotient_point_of_total_object {S : Scheme.{u}}
    {H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {M : Type*} [Category* M]
    (E : Pseudofunctor.CoGrothendieck H ≌ M) (P : M ⥤ Over S)
    (hE : E.functor ⋙ P = Pseudofunctor.CoGrothendieck.forget H) (y : M) (u : Over S)
    (β : u ≅ P.obj y) :
    ∃ p : (sliceExtension H).obj ⟨op u.left⟩,
      ∃ e : (sliceExtensionTotalComparison H ⋙ E.functor).obj ⟨u.left, p⟩ ≅ y,
        ∃ h1 h2, (P ⋙ Over.forget S).map e.hom = eqToHom h1 ≫ β.hom.left ≫ eqToHom h2 := by
  obtain ⟨a, e, he⟩ := exists_total_iso_of_base_iso E P hE y u β
  refine ⟨SliceExtension.mk u.hom a, e,
    congrArg (Over.forget S).obj (Functor.congr_obj hE ⟨u, a⟩), rfl, ?_⟩
  exact (congrArg (Over.forget S).map he).trans (((Over.forget S).map_comp _ _).trans
    ((congrArg (· ≫ β.hom.left) (eqToHom_map (Over.forget S) _)).trans
      (congrArg (eqToHom _ ≫ ·) (Category.comp_id _).symm)))

/-- Two points of an action quotient over `U` are isomorphic if their values in the total category
are isomorphic over the identity of `U`. -/
theorem nonempty_iso_of_vertical_total_iso {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (Y : FppfSliceStack S) (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    {U : Scheme.{u}}
    {a b : (sliceExtension (stackActionQuotientSlicePresentation G Y B).1).obj ⟨op U⟩}
    (Θ : (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G Y B).1 ⋙
          (stackActionQuotientSlicePresentation G Y B).2.val.functor).obj ⟨U, a⟩ ≅
        (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G Y B).1 ⋙
          (stackActionQuotientSlicePresentation G Y B).2.val.functor).obj ⟨U, b⟩)
    (hΘ : ∃ h, ((stackActionQuotientProjection G B ⋙ Over.forget S).map Θ.hom) = eqToHom h) :
    Nonempty (a ≅ b) := by
  let PY := stackActionQuotientSlicePresentation G Y B
  let cY := sliceExtensionTotalComparison PY.1 ⋙ PY.2.val.functor
  obtain ⟨hΘeq, hh⟩ := hΘ
  have := sliceExtensionTotalComparison_isEquivalence PY.1
  let φ := cY.preimageIso Θ
  have hcY : cY ⋙ (stackActionQuotientProjection G B) ⋙ Over.forget S =
      Pseudofunctor.CoGrothendieck.forget (sliceExtension PY.1) :=
    (congrArg (sliceExtensionTotalComparison PY.1 ⋙ · ⋙ Over.forget S) PY.2.property).trans
      (totalComparison_forget PY.1)
  have hφ : φ.hom.base = 𝟙 U := by
    have h := Functor.congr_hom hcY φ.hom
    have hmap : (cY ⋙ (stackActionQuotientProjection G B) ⋙ Over.forget S).map φ.hom =
        ((stackActionQuotientProjection G B ⋙ Over.forget S).map Θ.hom) := by
      simp only [φ, Functor.preimageIso_hom, Functor.comp_map, Functor.map_preimage]
    rw [hmap, hh] at h
    simp only [Pseudofunctor.CoGrothendieck.forget_map] at h
    refine (cancel_epi (eqToHom (Functor.congr_obj hcY ⟨U, a⟩))).1 ?_
    refine (cancel_mono (eqToHom (Functor.congr_obj hcY ⟨U, b⟩).symm)).1 ?_
    refine (Category.assoc _ _ _).trans (h.symm.trans ?_)
    exact ((congrArg (· ≫ eqToHom _) (Category.comp_id _)).trans (eqToHom_trans _ _)).symm
  have key : ∀ m : (⟨U, a⟩ : Pseudofunctor.CoGrothendieck (sliceExtension PY.1)) ⟶ ⟨U, b⟩,
      m.base = 𝟙 U → Nonempty (a ≅ b) := by
    rintro ⟨bb, mm⟩ hb
    change bb = 𝟙 U at hb
    subst hb
    have := sliceExtension_isGroupoid
      (stackActionQuotient_isStack G Y B PY.1 PY.2.val PY.2.property).1 U
    exact ⟨asIso (mm ≫ ((sliceExtension PY.1).mapId ⟨op U⟩).hom.toNatTrans.app b)⟩
  exact key φ.hom hφ

/-- A morphism which becomes the identity after composing with identifications of its ends is an
identification. -/
theorem eq_eqToHom_of_conj_eq_id {C : Type*} [Category* C] {P R U : C} (f : P ⟶ R) (a : U = P)
    (b : R = U) (h : eqToHom a ≫ f ≫ eqToHom b = 𝟙 U) : f = eqToHom (a.symm.trans b.symm) := by
  subst a
  subst b
  simpa using h

/-- A point of `X` whose image under the underlying map of an equivariant map is isomorphic to a
point `x` of `Y` over `b` is a point over `b` whose image in the fibre is isomorphic to `x`. -/
theorem exists_fibre_point_of_underlyingMap_iso {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X Y : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val) (f : A.action ⟶ B.action)
    {U : Scheme.{u}} (b : U ⟶ S) (x : Y.val.obj ⟨op (Over.mk b)⟩)
    (w : (StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor.obj ⟨op U⟩)
    (hw : Nonempty (((coherentActionUnderlyingMap G X A Y B f).left.app ⟨op U⟩).toFunctor.obj w ≅
      (show (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor.obj ⟨op U⟩
        from SliceExtension.mk (F := Y.val) b x))) :
    ∃ (f' : X.val ⟶ Y.val)
      (_ : HEq ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft f) f')
      (x0 : X.val.obj ⟨op (Over.mk b)⟩),
      Nonempty ((f'.app ⟨op (Over.mk b)⟩).toFunctor.obj x0 ≅ x) := by
  obtain ⟨hwiso⟩ := hw
  obtain ⟨b', x0, hwmk⟩ : ∃ b' x0, SliceExtension.mk b' x0 = w :=
    ⟨SliceExtension.g w, (SliceExtension.base_eq w).symm ▸ w.1.fiber, SliceExtension.mk_eta w⟩
  subst hwmk
  let f' : X.val ⟶ Y.val := A.restrict ▸ B.restrict ▸
    (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft f
  have hgunder : SliceExtension.g
      (((coherentActionUnderlyingMap G X A Y B f).left.app ⟨op U⟩).toFunctor.obj
        (SliceExtension.mk b' x0)) = b' := by
    have h1 : (((coherentActionUnderlyingMap G X A Y B f).left.app ⟨op U⟩).toFunctor.obj
        (SliceExtension.mk b' x0)).1 =
        ⟨Over.mk b', (f'.app ⟨op (Over.mk b')⟩).toFunctor.obj x0⟩ := by
      rw [coherentActionUnderlyingMap_eq]
      exact StackOver.ofSliceMap_obj_val X.property.1 Y.property.1 X.property.2 Y.property.2
        f' U (SliceExtension.mk b' x0)
    have h1' : ((coherentActionUnderlyingMap G X A Y B f).left.app ⟨op U⟩).toFunctor.obj
        (SliceExtension.mk b' x0) =
        SliceExtension.mk b' ((f'.app ⟨op (Over.mk b')⟩).toFunctor.obj x0) :=
      Subtype.ext h1
    exact congrArg SliceExtension.g h1'
  have hg : SliceExtension.g
      (((coherentActionUnderlyingMap G X A Y B f).left.app ⟨op U⟩).toFunctor.obj
        (SliceExtension.mk b' x0)) = b :=
    (SliceExtension.g_eq_of_hom hwiso.hom).trans rfl
  have hb : b = b' := (hgunder.symm.trans hg).symm
  subst hb
  have hp : HEq ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft f)
      f' := by
    have aux : ∀ {P Q Xv Yv : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
        (hA : P = Xv) (hB : Q = Yv) (w : P ⟶ Q),
        HEq w (show Xv ⟶ Yv from hA ▸ hB ▸ w) := by
      intro P Q Xv Yv hA hB w
      cases hA
      cases hB
      rfl
    exact aux A.restrict B.restrict _
  -- The fibre isomorphism over `Over.mk b` comparing the two points of `Y`.
  have hj : Nonempty ((f'.app ⟨op (Over.mk b)⟩).toFunctor.obj x0 ≅ x) := by
    let zX : Pseudofunctor.CoGrothendieck (sliceExtension X.val) :=
      ⟨U, SliceExtension.mk b x0⟩
    let hcomp := (coherentActionUnderlyingMapComparison G X A Y B f).app zX
    let I2 := (sliceExtensionTotalComparison Y.val).mapIso
      ((Pseudofunctor.CoGrothendieck.ι (sliceExtension Y.val) U).mapIso hwiso)
    let I := hcomp.symm ≪≫ I2
    have hIbase : I.hom.base = 𝟙 (Over.mk b) := by
      apply Over.OverMorphism.ext
      show I.hom.base.left = 𝟙 U
      have hcompbase : ∃ h, hcomp.hom.base = eqToHom h := by
        have hv := coherentActionUnderlyingMapComparison_vertical G X A Y B f zX
        have l := IsHomLift.fac' (Pseudofunctor.CoGrothendieck.forget Y.val)
          (𝟙 ((sliceExtensionTotalComparison X.val).obj zX).base)
          ((coherentActionUnderlyingMapComparison G X A Y B f).hom.app zX)
        rw [Category.id_comp, eqToHom_trans] at l
        exact ⟨_, l⟩
      have hinvbase : ∃ h, hcomp.inv.base = eqToHom h := by
        obtain ⟨h, hh⟩ := hcompbase
        refine ⟨h.symm, ?_⟩
        have h2 := congrArg Pseudofunctor.CoGrothendieck.Hom.base (Iso.inv_hom_id hcomp)
        simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
          Pseudofunctor.CoGrothendieck.categoryStruct_id_base, hh] at h2
        refine (cancel_mono (eqToHom h)).1 ?_
        rw [h2]
        exact (eqToHom_trans h.symm h).symm
      have hI2left : ∃ h, I2.hom.base.left = eqToHom h := by
        have h := sliceExtensionTotalComparison_map_base_left Y.val
          ((Pseudofunctor.CoGrothendieck.ι (sliceExtension Y.val) U).map hwiso.hom)
        have hbase : ((Pseudofunctor.CoGrothendieck.ι (sliceExtension Y.val) U).map
            hwiso.hom).base = 𝟙 U :=
          Pseudofunctor.CoGrothendieck.ι_map_base _ _ _
        rw [hbase] at h
        let xI := (Pseudofunctor.CoGrothendieck.ι (sliceExtension Y.val) U).obj
          (((coherentActionUnderlyingMap G X A Y B f).left.app ⟨op U⟩).toFunctor.obj
            (SliceExtension.mk b x0))
        let yI := (Pseudofunctor.CoGrothendieck.ι (sliceExtension Y.val) U).obj
          (SliceExtension.mk b x)
        show ∃ h, ((sliceExtensionTotalComparison Y.val).map
          ((Pseudofunctor.CoGrothendieck.ι (sliceExtension Y.val) U).map hwiso.hom)).base.left =
          eqToHom h
        exact ⟨_, eq_eqToHom_of_conj_eq_id _ xI.fiber.2.symm yI.fiber.2 h⟩
      obtain ⟨hinvh, hinv⟩ := hinvbase
      obtain ⟨hI2h, hI2lefteq⟩ := hI2left
      set_option backward.isDefEq.respectTransparency false in
      rw [show I.hom = hcomp.inv ≫ I2.hom from rfl,
        Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, Over.comp_left, hinv, hI2lefteq,
        Over.eqToHom_left, eqToHom_trans]
      exact eqToHom_refl U rfl
    have key : ∀ m : (⟨Over.mk b, (f'.app ⟨op (Over.mk b)⟩).toFunctor.obj x0⟩ :
        Pseudofunctor.CoGrothendieck Y.val) ⟶ ⟨Over.mk b, x⟩,
        m.base = 𝟙 (Over.mk b) →
        Nonempty ((f'.app ⟨op (Over.mk b)⟩).toFunctor.obj x0 ≅ x) := by
      rintro ⟨bb, mm⟩ hb2
      change bb = 𝟙 (Over.mk b) at hb2
      subst hb2
      have := Y.property.1 (op (Over.mk b))
      exact ⟨asIso (mm ≫ (Y.val.mapId ⟨op (Over.mk b)⟩).hom.toNatTrans.app x)⟩
    exact key I.hom hIbase
  exact ⟨f', hp, x0, hj⟩

/-- If an isomorphism is chosen over the inverse of a comparison `Θ`, then the composite with `Θ`
of its image is vertical. -/
theorem exists_map_comp_eq_eqToHom {MA MB C : Type*} [Category* MA] [Category* MB] [Category* C]
    (T : MA ⥤ MB) (RA : MA ⥤ C) (RB : MB ⥤ C) (hT : T ⋙ RB = RA) {x x' : MA} {y z w : MB}
    (φ : x ⟶ x') (Θ : T.obj x' ≅ z) (e : z ⟶ w) (t : y ⟶ T.obj x)
    (ht : ∃ h, RB.map t = eqToHom h) (he : ∃ h, RB.map e = eqToHom h) {V : C}
    (hV : V = RB.obj z) (β : V ⟶ RA.obj x')
    (hβ : β = eqToHom hV ≫ RB.map Θ.inv ≫ eqToHom (Functor.congr_obj hT x'))
    (hφ : ∃ h1 h2, RA.map φ = eqToHom h1 ≫ β ≫ eqToHom h2) :
    ∃ h, RB.map (t ≫ T.map φ ≫ Θ.hom ≫ e) = eqToHom h := by
  subst hT
  subst hV
  obtain ⟨h1, ht⟩ := ht
  obtain ⟨h2, he⟩ := he
  obtain ⟨h3, h4, hφ⟩ := hφ
  have hφ' : RB.map (T.map φ) = eqToHom h3 ≫ RB.map Θ.inv := by
    refine Eq.trans hφ ?_
    rw [hβ]
    simp
  refine ⟨h1.trans (h3.trans h2), ?_⟩
  rw [RB.map_comp, RB.map_comp, RB.map_comp, ht, he, hφ', Category.assoc, ← RB.map_comp_assoc,
    Iso.inv_hom_id, RB.map_id, Category.id_comp, eqToHom_trans, eqToHom_trans]

/-- Let `T` compare two categories presented by slice pseudofunctors, compatibly with a map `m` of
their extensions. A point of the target whose value is isomorphic over the base to the image of an
object of the source is isomorphic to the image under `m` of a point of the source. -/
theorem exists_point_of_total_object_map {S : Scheme.{u}}
    {HX HY : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {MA MB : Type*} [Category* MA]
    [Category* MB] (E : Pseudofunctor.CoGrothendieck HX ≌ MA) (PA : MA ⥤ Over S)
    (hE : E.functor ⋙ PA = Pseudofunctor.CoGrothendieck.forget HX)
    (cY : Pseudofunctor.CoGrothendieck (sliceExtension HY) ⥤ MB) (PB : MB ⥤ Over S)
    (T : MA ⥤ MB) (hT : T ⋙ PB = PA) (m : sliceExtension HX ⟶ sliceExtension HY)
    (eQ : Pseudofunctor.CoGrothendieck.map m ⋙ cY ≅
      (sliceExtensionTotalComparison HX ⋙ E.functor) ⋙ T)
    (heQ : ∀ x, ∃ h, PB.map (eQ.hom.app x) = eqToHom h)
    (desc : ∀ {U : Scheme.{u}} {a b : (sliceExtension HY).obj ⟨op U⟩}
      (Θ : cY.obj ⟨U, a⟩ ≅ cY.obj ⟨U, b⟩),
      (∃ h, (PB ⋙ Over.forget S).map Θ.hom = eqToHom h) → Nonempty (a ≅ b))
    {y : MA} {z : MB} (Θ : T.obj y ≅ z) (u : Over S) (hz : PB.obj z = u)
    (q : (sliceExtension HY).obj ⟨op u.left⟩) (e : z ≅ cY.obj ⟨u.left, q⟩)
    (he : ∃ h, (PB ⋙ Over.forget S).map e.hom = eqToHom h) :
    ∃ p : (sliceExtension HX).obj ⟨op u.left⟩,
      Nonempty ((m.app ⟨op u.left⟩).toFunctor.obj p ≅ q) := by
  have hTy : PB.obj (T.obj y) = PA.obj y := Functor.congr_obj hT y
  let β : u ≅ PA.obj y := eqToIso hz.symm ≪≫ (PB.mapIso Θ).symm ≪≫ eqToIso hTy
  obtain ⟨p, φ, hφ⟩ := exists_quotient_point_of_total_object E PA hE y u β
  obtain ⟨hq, hq'⟩ := heQ ⟨u.left, p⟩
  have hβ : β.hom.left = eqToHom (congrArg (Over.forget S).obj hz.symm) ≫
      (PB ⋙ Over.forget S).map Θ.inv ≫ eqToHom (congrArg (Over.forget S).obj hTy) :=
    ((Over.forget S).map_comp _ _).trans (congrArg₂ (· ≫ ·) (eqToHom_map (Over.forget S) hz.symm)
      (((Over.forget S).map_comp _ _).trans
        (congrArg ((Over.forget S).map (PB.map Θ.inv) ≫ ·) (eqToHom_map (Over.forget S) hTy))))
  exact ⟨p, desc ((eQ.app ⟨u.left, p⟩) ≪≫ T.mapIso φ ≪≫ Θ ≪≫ e)
    (exists_map_comp_eq_eqToHom T (PA ⋙ Over.forget S) (PB ⋙ Over.forget S)
      (congrArg (· ⋙ Over.forget S) hT) φ.hom Θ e.hom (eQ.hom.app ⟨u.left, p⟩)
      ⟨congrArg (Over.forget S).obj hq,
        (congrArg (Over.forget S).map hq').trans (eqToHom_map (Over.forget S) hq)⟩
      he (congrArg (Over.forget S).obj hz.symm) β.hom.left hβ hφ)⟩

/-- Compatible charts by the total categories of two actions carry an isomorphism in a fibre of the
target action to an isomorphism of values. -/
theorem nonempty_chart_iso_of_fibre_iso {S : Scheme.{u}} {G : Grp (Over S)}
    {X Y : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y) (f : A.action ⟶ B.action)
    (f' : X ⟶ Y)
    (hp : HEq ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft f) f')
    {MA MB : Type*} [Category* MA] [Category* MB] (Φ : A.action.Grothendieckᵒᵖ ⥤ MA)
    (Ψ : B.action.Grothendieckᵒᵖ ⥤ MB) (T : MA ⥤ MB)
    (i : Φ ⋙ T ≅ (Pseudofunctor.Grothendieck.map f).op ⋙ Ψ) (V : Over S)
    (x0 : X.obj ⟨op V⟩) (x : Y.obj ⟨op V⟩) (j : (f'.app ⟨op V⟩).toFunctor.obj x0 ≅ x) :
    Nonempty (T.obj (Φ.obj (op ((actionFiberInclusion A V).obj x0))) ≅
      Ψ.obj (op ((actionFiberInclusion B V).obj x))) := by
  have hobj : (Pseudofunctor.Grothendieck.map f).obj ((actionFiberInclusion A V).obj x0) =
      (actionFiberInclusion B V).obj ((f'.app ⟨op V⟩).toFunctor.obj x0) :=
    Functor.congr_obj (_root_.HodgeAtoms.actionFiberInclusion_comp_map A B f f' hp V) x0
  exact ⟨i.app (op ((actionFiberInclusion A V).obj x0)) ≪≫
    Ψ.mapIso (eqToIso hobj ≪≫ (actionFiberInclusion B V).mapIso j).op.symm⟩

/-- For an equivariant map of coherent actions there is a chart of the target quotient by marked
trivial torsors such that a point of the target quotient charted by a point of the target stack
that lifts to the source stack lifts to the source quotient. -/
theorem exists_chart_with_quotient_lift {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X Y : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val) (f : A.action ⟶ B.action) :
    ∃ (Ψ : B.action.Grothendieckᵒᵖ ⥤ StackActionQuotientTotal G B),
      Ψ.Full ∧ Ψ.Faithful ∧
      Ψ ⋙ stackActionQuotientProjection G B =
        (Pseudofunctor.Grothendieck.forget B.action ⋙
          Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).op ⋙ unopUnop (Over S) ∧
      (∀ y : StackActionQuotientTotal G B,
        (∃ t : y.base.base ⟶ ((torsorTotalSpace G).obj y.base).X, t ≫ y.base.fiber.π = 𝟙 _) →
          ∃ z, Nonempty (Ψ.obj z ≅ y)) ∧
      ∀ {U : Scheme.{u}} (b : U ⟶ S) (x : Y.val.obj ⟨op (Over.mk b)⟩)
        (w : (StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor.obj ⟨op U⟩),
        Nonempty (((coherentActionUnderlyingMap G X A Y B f).left.app ⟨op U⟩).toFunctor.obj w ≅
          (show (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor.obj ⟨op U⟩
            from SliceExtension.mk (F := Y.val) b x)) →
        ∀ q : (stackActionQuotient G Y B).X.toSchPseudofunctor.obj ⟨op U⟩,
          (∃ e : Ψ.obj (op ((actionFiberInclusion B (Over.mk b)).obj x)) ≅
              (stackActionQuotientSlicePresentation G Y B).2.val.functor.obj
                ((sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G Y B).1).obj
                  ⟨U, q⟩),
            ∃ h, (stackActionQuotientProjection G B ⋙ Over.forget S).map e.hom = eqToHom h) →
          ∃ p : (stackActionQuotient G X A).X.toSchPseudofunctor.obj ⟨op U⟩,
            Nonempty (((stackActionQuotientMap G X Y A B f).left.app ⟨op U⟩).toFunctor.obj p ≅ q) := by
  obtain ⟨Φ, Ψ, hΦfull, hΦfaith, hΨfull, hΨfaith, hΨproj, hΨsec, hΦsec, hΦess, hΨess,
    ⟨hcompat⟩⟩ :=
    exists_stackActionQuotient_labelledCharts G (A := A) (D := B) f X.property.1 Y.property.1
  refine ⟨Ψ, hΨfull, hΨfaith, hΨproj, hΨess, ?_⟩
  obtain ⟨eQ, heQ⟩ := exists_quotientMap_comparison G X Y A B f
  intro U b x w hw q hq
  obtain ⟨e, hevert⟩ := hq
  obtain ⟨f', hp, x0, ⟨j⟩⟩ := exists_fibre_point_of_underlyingMap_iso G X Y A B f b x w hw
  obtain ⟨Θ⟩ := nonempty_chart_iso_of_fibre_iso A B f f' hp Φ Ψ (stackActionQuotientTotalMap G f)
    hcompat (Over.mk b) x0 x j
  exact exists_point_of_total_object_map (stackActionQuotientSlicePresentation G X A).2.val
    (stackActionQuotientProjection G A) (stackActionQuotientSlicePresentation G X A).2.property
    (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G Y B).1 ⋙
      (stackActionQuotientSlicePresentation G Y B).2.val.functor)
    (stackActionQuotientProjection G B) (stackActionQuotientTotalMap G f)
    (stackActionQuotientTotalMap_comp_projection G f) (stackActionQuotientMap G X Y A B f).left
    eQ heQ (fun Θ hΘ => nonempty_iso_of_vertical_total_iso G Y B Θ hΘ) Θ (Over.mk b)
    (Functor.congr_obj hΨproj _) q e hevert

end HodgeAtoms.Stack
