module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas_public.conormalTranslationQuotient
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.trivialization
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Group
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import HodgeAtoms.Nodes.«def».stack_layer.geometric_torsor_comparison
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.is_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.fibered_category_pseudofunctor_public.fiberedCategory_hasPseudofunctor.shrink_homs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.quotient_groupoid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.site_instances
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.total_space_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice.api
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory MonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

/-- The inverse of precomposition with the identity functor on total categories. -/
private def coGrothendieckIdPrecompInv {C : Type*} [Category* C]
    (P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat) :
    P.CoGrothendieck ⥤ ((𝟭 C).op.toPseudofunctor.comp P).CoGrothendieck where
  obj y := ⟨y.base, y.fiber⟩
  map m := ⟨m.base, m.fiber⟩
  map_id y :=
    (congrArg (fun m : y ⟶ y =>
        (⟨m.base, m.fiber⟩ :
          (⟨y.base, y.fiber⟩ : ((𝟭 C).op.toPseudofunctor.comp P).CoGrothendieck) ⟶
            ⟨y.base, y.fiber⟩))
      (CategoryTheory.Functor.map_id (coGrothendieckPrecomp (𝟭 C) P)
        ⟨y.base, y.fiber⟩)).symm
  map_comp {x y z} f g :=
    (congrArg (fun m : x ⟶ z =>
        (⟨m.base, m.fiber⟩ :
          (⟨x.base, x.fiber⟩ : ((𝟭 C).op.toPseudofunctor.comp P).CoGrothendieck) ⟶
            ⟨z.base, z.fiber⟩))
      (CategoryTheory.Functor.map_comp (coGrothendieckPrecomp (𝟭 C) P)
        (X := ⟨x.base, x.fiber⟩) (Y := ⟨y.base, y.fiber⟩) (Z := ⟨z.base, z.fiber⟩)
        ⟨f.base, f.fiber⟩ ⟨g.base, g.fiber⟩)).symm

/-- The inverse of precomposition with the identity functor is an equivalence. -/
private theorem coGrothendieckIdPrecompInv_isEquivalence {C : Type*} [Category* C]
    (P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat) : (coGrothendieckIdPrecompInv P).IsEquivalence := by
  have : (coGrothendieckIdPrecompInv P).Faithful :=
    ⟨fun h => congrArg (coGrothendieckPrecomp (𝟭 C) P).map h⟩
  have : (coGrothendieckIdPrecompInv P).Full := ⟨fun h => ⟨⟨h.base, h.fiber⟩, rfl⟩⟩
  have : (coGrothendieckIdPrecompInv P).EssSurj :=
    ⟨fun y => ⟨⟨y.base, y.fiber⟩, ⟨Iso.refl _⟩⟩⟩
  exact { }

/-- The total space of the symmetric algebra of a finite locally free sheaf is smooth. -/
private theorem smooth_relativeSpec_symmetricAlgebra {U : Scheme.{0}}
    (V : QuasicoherentSheaf U) (hV : Scheme.Modules.isFiniteLocallyFree U V.obj) :
    Smooth ((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X.hom := by
  let E : FiniteLocallyFreeSheaf U := ⟨V.obj, hV⟩
  have h := SmoothAmbientConeQuotient.smooth_totalSpaceScheme (FiniteLocallyFreeSheaf.dual E)
  let e : V ≅ (FiniteLocallyFreeSheaf.toQuasicoherent U).obj
      (FiniteLocallyFreeSheaf.dual (FiniteLocallyFreeSheaf.dual E)) :=
    (FiniteLocallyFreeSheaf.toQuasicoherent U).mapIso (FiniteLocallyFreeSheaf.evalIso E)
  let e' := (MorphismProperty.Over.forget @IsAffineHom ⊤ U).mapIso
    ((relativeSpec U).mapIso ((symmetricAlgebra U).mapIso e).op)
  change Smooth ((MorphismProperty.Over.forget @IsAffineHom ⊤ U).obj
    ((relativeSpec U).obj (op ((symmetricAlgebra U).obj V)))).hom
  rw [← Over.w e'.inv]
  have : IsIso e'.inv.left := (inferInstance : IsIso ((Over.forget U).map e'.inv))
  exact MorphismProperty.comp_mem @Smooth _ _ inferInstance h

/-- A point of the tangent group translates a linear functional by its image under the
differential. -/
private theorem homAddEquiv_translation_smul {U : Scheme.{0}} {I V : QuasicoherentSheaf U}
    (d : I ⟶ V) {T : Over U}
    (m : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X)
    (z : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X) :
    letI := conormalTranslationGrpObjAdapter V
    letI := conormalTranslationAction d
    relativeSpecSymmetricAlgebraHomAddEquiv I T (m • z) =
      ((linearFunctionalsPresheaf U).map d.op).app (op T)
          (relativeSpecSymmetricAlgebraHomAddEquiv V T m) +
        relativeSpecSymmetricAlgebraHomAddEquiv I T z := by
  let := conormalTranslationGrpObjAdapter V
  let := conormalTranslationAction d
  have hsmul : m • z = CartesianMonoidalCategory.lift (m ≫
      ((relativeSpecSymmetricAlgebraAddGrp U).map d.op).hom.hom) z ≫
      AddMonObj.add (X := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X) := by
    show CartesianMonoidalCategory.lift m z ≫
      γ[((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X,
        ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X] = _
    rw [show γ[((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X,
        ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X] =
      CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.fst _ _ ≫
          ((relativeSpecSymmetricAlgebraAddGrp U).map d.op).hom.hom)
        (CartesianMonoidalCategory.snd _ _) ≫
        AddMonObj.add (X := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X) from rfl]
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
      rw [← Category.assoc, CartesianMonoidalCategory.lift_fst]
    · simp
  rw [hsmul]
  erw [relativeSpecSymmetricAlgebraHomAddEquiv_comp_add_eq_add_comp_fst_comp_snd]
  erw [CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd]
  congr 1
  exact relativeSpecSymmetricAlgebraHomAddEquiv_comp_relativeSpec_map d T m

/-- The slice comparison, the inverse of `β` and the hom-shrinking comparison compose to an
equivalence over the schemes over `U` from the total category of the slice extension of `Q`. -/
private theorem exists_coGrothendieck_ofSlice_equivalence {U : Scheme.{0}}
    {Q : LocallyDiscrete (Over U)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (hG : ∀ V : (Over U)ᵒᵖ, IsGroupoid (Q.obj ⟨V⟩))
    (hs : Q.IsStack (Scheme.fppfTopology.over U))
    (R : LocallyDiscrete (Over U)ᵒᵖ ⥤ᵖ Cat.{1, 1}) [∀ W, LocallySmall.{0} (R.obj W)]
    (β : (show LocallyDiscrete (Over U)ᵒᵖ ⥤ᵖ Cat.{0, 1} from Pseudofunctor.shrinkHoms.{0} R) ⟶
      (𝟭 (Over U)).op.toPseudofunctor.comp Q)
    [∀ W, (β.app W).toFunctor.IsEquivalence] :
    ∃ eG : (StackOver.ofSlice Q hG hs).X.toSchPseudofunctor.CoGrothendieck ≌ R.CoGrothendieck,
      (∀ x, (eG.functor.obj x).base = Over.mk
        ((((StackOver.ofSlice Q hG hs).toBase.app ⟨op x.base⟩).toFunctor.obj
          x.fiber).down.as)) ∧
      (∀ {x y : (StackOver.ofSlice Q hG hs).X.toSchPseudofunctor.CoGrothendieck}
          (m : x ⟶ y), Functor.IsHomLift (Over.forget U) m.base (eG.functor.map m).base) ∧
      ∀ (T : Over U) (ξ : Q.obj ⟨op T⟩),
        ∃ (w : (Pseudofunctor.shrinkHoms.{0} R).obj ⟨op T⟩)
          (_ : (β.app ⟨op T⟩).toFunctor.obj w ≅ ξ)
          (e' : eG.functor.obj ⟨T.left, SliceExtension.mk (F := Q) T.hom ξ⟩ ≅
            (⟨T, (ShrinkHoms.inverse (R.obj ⟨op T⟩)).obj w⟩ : R.CoGrothendieck)),
          Functor.IsHomLift (Over.forget U) (𝟙 T.left) e'.hom.base := by
  let E := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence β
  have hEinv : ∀ W, (E.inv.app W).toFunctor.IsEquivalence := fun W => by
    rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app]
    exact (β.app W).toFunctor.asEquivalence.isEquivalence_inverse
  have := coGrothendieckMap_isEquivalence E.inv hEinv
  have := sliceExtensionTotalComparison_isEquivalence Q
  have := coGrothendieckIdPrecompInv_isEquivalence Q
  let C1 := sliceExtensionTotalComparison Q
  let G0 := coGrothendieckIdPrecompInv Q ⋙ Pseudofunctor.CoGrothendieck.map E.inv
  let C2 : (show LocallyDiscrete (Over U)ᵒᵖ ⥤ᵖ Cat.{0, 1} from
      Pseudofunctor.shrinkHoms.{0} R).CoGrothendieck ⥤ R.CoGrothendieck :=
    shrinkHomsTotalComparison R
  have : C2.IsEquivalence := HodgeAtoms.shrinkHomsTotalComparison_isEquivalence R
  let eG : (sliceExtension Q).CoGrothendieck ≌ R.CoGrothendieck :=
    C1.asEquivalence.trans (G0.asEquivalence.trans C2.asEquivalence)
  refine ⟨eG, ?_, ?_, ?_⟩
  · rintro ⟨S, y⟩
    have key : ∀ (g : S ⟶ U) (ξ : Q.obj ⟨op (Over.mk g)⟩),
        (SliceExtension.mk (F := Q) g ξ).1.base = Over.mk
          ((((StackOver.ofSlice Q hG hs).toBase.app ⟨op S⟩).toFunctor.obj
            (SliceExtension.mk (F := Q) g ξ)).down.as) := fun g ξ => by
      rw [StackOver.ofSlice_toBase_mk]
      rfl
    exact SliceExtension.mk_eta (F := Q) (show (totalProj Q).Fiber S from y) ▸ key _ _
  · intro x y m
    let m' : (show (sliceExtension Q).CoGrothendieck from x) ⟶ y := m
    have n := (sliceExtensionTotalComparisonProjection Q).hom.naturality m'
    change Functor.IsHomLift (Over.forget U) m'.base (C1.map m').base
    exact IsHomLift.of_fac' (Over.forget U) m'.base (C1.map m').base x.fiber.2 y.fiber.2
      (((comp_eqToHom_iff y.fiber.2 _ _).1 n).trans (Category.assoc _ _ _))
  · intro T ξ
    let w := (E.inv.app ⟨op T⟩).toFunctor.obj ξ
    exact ⟨w, (β.app ⟨op T⟩).toFunctor.asEquivalence.counitIso.app ξ,
      Iso.refl (C := R.CoGrothendieck) ⟨T, (ShrinkHoms.inverse (R.obj ⟨op T⟩)).obj w⟩,
      IsHomLift.id rfl⟩

/-- The quotient of the dual of `I` by the dual of a finite locally free `V` through `d` is the
quotient of the abelian sheaves of linear functionals: the total categories are equivalent over
the schemes over `U`, and the trivial torsor at a point `t` goes to an object trivialized at the
linear functional of `t`. -/
@[blueprint "conormal_translation_quotient_abelian_comparison"]
theorem conormalTranslationQuotient_abelianComparison {U : Scheme.{0}}
    {I V : QuasicoherentSheaf U} (d : I ⟶ V)
    (hV : Scheme.Modules.isFiniteLocallyFree U V.obj)
    (hA : Presheaf.IsSheaf (Scheme.fppfTopology.over U)
      ((linearFunctionalsPresheaf U).obj (op V)))
    (hB : Presheaf.IsSheaf (Scheme.fppfTopology.over U)
      ((linearFunctionalsPresheaf U).obj (op I))) :
    let J := Scheme.fppfTopology.over U
    let A : Sheaf J AddCommGrpCat.{0} := ⟨(linearFunctionalsPresheaf U).obj (op V), hA⟩
    let B : Sheaf J AddCommGrpCat.{0} := ⟨(linearFunctionalsPresheaf U).obj (op I), hB⟩
    let δ : A ⟶ B := ⟨(linearFunctionalsPresheaf U).map d.op⟩
    let G := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X
    let C := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X
    letI := conormalTranslationGrpObjAdapter V
    letI := conormalTranslationAction d
    ∃ eG : (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck ≌
        (abelianQuotientStack J A B δ).CoGrothendieck,
      (∀ x, (eG.functor.obj x).base = Over.mk
        ((((conormalTranslationQuotient d).toBase.app ⟨op x.base⟩).toFunctor.obj
          x.fiber).down.as)) ∧
      (∀ {x y : (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck}
          (m : x ⟶ y), Functor.IsHomLift (Over.forget U) m.base (eG.functor.map m).base) ∧
      ∀ (T : Over U) (trivial : QuotientStackObj G C T),
        ∃ (q : sliceQuotientObjects J A B δ T)
          (e' : eG.functor.obj ⟨T.left, SliceExtension.mk (F := quotientSlice G C) T.hom trivial⟩ ≅
            (⟨T, q⟩ : (abelianQuotientStack J A B δ).CoGrothendieck)),
          Functor.IsHomLift (Over.forget U) (𝟙 T.left) e'.hom.base ∧
          ∀ (t : T ⟶ C) (e : trivial.E ≅ G ⊗ T),
            trivial.π = e.hom ≫ CartesianMonoidalCategory.snd G T →
            trivial.eps = e.hom ≫ MonoidalCategory.tensorHom (𝟙 G) t ≫ γ[G, C] →
            Nonempty (QuotientObject.Trivialization J A B δ T q
              (relativeSpecSymmetricAlgebraHomAddEquiv I T t)) := by
  intro J A B δ G C
  let := conormalTranslationGrpObjAdapter V
  let := conormalTranslationAction d
  have : Smooth G.hom := smooth_relativeSpec_symmetricAlgebra V hV
  have : IsAffineHom G.hom := ((relativeSpec U).obj (op ((symmetricAlgebra U).obj V))).prop
  have : ∀ W, LocallySmall.{0} ((abelianQuotientStack J A B δ).obj W) := fun W =>
    abelianQuotientStack_locallySmall J A B δ W.as
  have hP : (Pseudofunctor.shrinkHoms.{0} (abelianQuotientStack J A B δ)).IsPrestack J :=
    (abelianQuotientStack_shrinkHoms_isStack δ).toIsPrestack
  have hJ : (𝟭 (Over U)).inducedTopology (Scheme.fppfTopology.over U) = J := by
    ext X S
    rw [Functor.mem_inducedTopology_iff_of_isCoverDense, Sieve.functorPushforward_id]
    rfl
  let M : TranslationModel (𝟭 (Over U)) δ G C :=
    { grp := fun Y => (relativeSpecSymmetricAlgebraHomAddEquiv V Y).symm.toEquiv
      pt := fun Y => (relativeSpecSymmetricAlgebraHomAddEquiv I Y).symm.toEquiv
      grp_map := fun {Y Z} f a => by
        apply (relativeSpecSymmetricAlgebraHomAddEquiv V Y).injective
        refine ((relativeSpecSymmetricAlgebraHomAddEquiv V Y).apply_symm_apply _).trans ?_
        refine Eq.trans ?_ (relativeSpecSymmetricAlgebraHomAddEquiv_comp V f
          ((relativeSpecSymmetricAlgebraHomAddEquiv V Z).symm a)).symm
        rw [AddEquiv.apply_symm_apply]
      pt_map := fun {Y Z} f b => by
        apply (relativeSpecSymmetricAlgebraHomAddEquiv I Y).injective
        refine ((relativeSpecSymmetricAlgebraHomAddEquiv I Y).apply_symm_apply _).trans ?_
        refine Eq.trans ?_ (relativeSpecSymmetricAlgebraHomAddEquiv_comp I f
          ((relativeSpecSymmetricAlgebraHomAddEquiv I Z).symm b)).symm
        rw [AddEquiv.apply_symm_apply]
      grp_add := fun Y a b => map_add (relativeSpecSymmetricAlgebraHomAddEquiv V Y).symm a b
      pt_add := fun Y a b => by
        apply (relativeSpecSymmetricAlgebraHomAddEquiv I Y).injective
        refine ((relativeSpecSymmetricAlgebraHomAddEquiv I Y).apply_symm_apply _).trans ?_
        refine Eq.trans ?_ (homAddEquiv_translation_smul d
          ((relativeSpecSymmetricAlgebraHomAddEquiv V Y).symm a)
          ((relativeSpecSymmetricAlgebraHomAddEquiv I Y).symm b)).symm
        rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] }
  obtain ⟨β, ρ, hβ, haction, -, -⟩ := exists_geometric_torsor_comparison hJ M hP
  have : ∀ W, (β.app W).toFunctor.IsEquivalence := fun W => hβ W.as.unop
  obtain ⟨eG, hbase, hlift, hatlas⟩ := exists_coGrothendieck_ofSlice_equivalence
    (Q := quotientSlice G C)
    (fun V => show IsGroupoid (QuotientStackObj G C V.unop) from inferInstance)
    (quotientSlice_isStack G C) (abelianQuotientStack J A B δ) β
  refine ⟨eG, hbase, hlift, fun T trivial => ?_⟩
  obtain ⟨w, i, e', he'⟩ := hatlas T trivial
  refine ⟨_, e', he', fun t e hπ heps => ?_⟩
  let q := (ShrinkHoms.inverse ((abelianQuotientStack J A B δ).obj ⟨op T⟩)).obj w
  change Nonempty (QuotientObject.Trivialization J A B δ T q
    (relativeSpecSymmetricAlgebraHomAddEquiv I T t))
  let Qw : QuotientStackObj G C T := (β.app ⟨op T⟩).toFunctor.obj w
  let u : trivial.E ⟶ Qw.E := QuotientStackHom.u i.inv
  have hu1 : u ≫ Qw.π = trivial.π := QuotientStackHom.overT i.inv
  have hu2 : u ≫ Qw.eps = trivial.eps := QuotientStackHom.commutes i.inv
  let s0 : T ⟶ Qw.E := CartesianMonoidalCategory.lift (1 : T ⟶ G) (𝟙 T) ≫ e.inv ≫ u
  have hs1 : s0 ≫ Qw.π = 𝟙 T := by
    simp [s0, hu1, hπ]
  have hs2 : s0 ≫ Qw.eps = t := by
    simp [s0, hu2, heps]
    exact one_smul (T ⟶ G) t
  let s : (Over.post (𝟭 (Over U))).obj (Over.mk (𝟙 T)) ⟶ Over.mk Qw.π := Over.homMk s0 hs1
  let σ := (ρ T w).hom.app (op (Over.mk (𝟙 T))) s
  have hσ : q.toB (Over.mk (𝟙 T)) σ = relativeSpecSymmetricAlgebraHomAddEquiv I T t := by
    have h := (haction T w (Over.mk (𝟙 T)) 0 s).2
    have h' : (relativeSpecSymmetricAlgebraHomAddEquiv I T).symm (q.toB (Over.mk (𝟙 T)) σ) =
        t := h.trans hs2
    exact (AddEquiv.symm_apply_eq _).1 h'
  let sec : q.torsor.sheaf.obj.sections :=
    ⟨fun W => q.torsor.sheaf.obj.map (Over.mkIdTerminal.from W.unop).op σ, fun {W W'} f => by
      change (q.torsor.sheaf.obj.map _ ≫ q.torsor.sheaf.obj.map f) σ = _
      rw [← Functor.map_comp]
      congr 3
      exact congrArg Quiver.Hom.op (Over.mkIdTerminal.hom_ext _ _)⟩
  refine ⟨{ iso := asIso ((Sheaf.Torsor.trivialHomEquiv q.torsor).symm sec), toB_eq := ?_ }⟩
  intro W c
  rw [asIso_hom]
  erw [Sheaf.Torsor.trivialHomEquiv_symm_apply_hom_app]
  change q.toB W (abelianSheafToGrpSheafObjEquiv (A.over T) (op W) (Multiplicative.ofAdd c) •
    q.torsor.sheaf.obj.map (Over.mkIdTerminal.from W).op σ) = _
  rw [show Over.mkIdTerminal.from W = Over.homMk W.hom (Category.comp_id _) from
    Over.mkIdTerminal.hom_ext _ _]
  erw [q.equivariant, ← q.toB_natural, hσ]

end HodgeAtoms.Stack
