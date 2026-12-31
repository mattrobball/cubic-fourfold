module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleProj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.invertible_sheaf_projective_bundle_pi_is_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_module.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map_public.totalStackPresheafLift
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank
import TauCeti.AlgebraicGeometry.VectorBundle.Rank

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Two morphisms in a total fibre whose bases are heterogeneously equal are
heterogeneously equal once their endpoints are equal: the fibre component is discrete. -/
private theorem totalStack_hom_heq_of_base_heq
    {X : SchPseudofunctor.{u}} (F : X.CoGrothendieckᵒᵖ ⥤ Type u)
    {V : LocallyDiscrete Scheme.{u}ᵒᵖ}
    {a a' b b' : (totalStack (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F)).obj V}
    (ha : a = a') (hb : b = b') (φ : a ⟶ b) (ψ : a' ⟶ b')
    (hbase : HEq φ.base ψ.base) : HEq φ ψ := by
  subst ha; subst hb
  exact heq_of_eq (Pseudofunctor.CoGrothendieck.Hom.ext φ ψ (eq_of_heq hbase) Discrete.hom_eq)

/-- On total fibres, the projection followed by the lift of a section `s` of a presheaf
with unique values is the identity on objects. -/
private theorem totalStackPresheafLift_id_objEq
    {X : SchPseudofunctor.{u}} (F : X.CoGrothendieckᵒᵖ ⥤ Type u)
    (s : ∀ y : X.CoGrothendieck, F.obj (Opposite.op ((Pseudofunctor.CoGrothendieck.map
      (Pseudofunctor.StrongTrans.id X)).obj y)))
    (hs : ∀ {y' y : X.CoGrothendieck} (f : y' ⟶ y),
      s y' = F.map ((Pseudofunctor.CoGrothendieck.map
        (Pseudofunctor.StrongTrans.id X)).map f).op (s y))
    (hF : ∀ x : X.CoGrothendieck, Unique (F.obj (Opposite.op x)))
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (z : (totalStack (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F)).obj V) :
    (((totalStackProj (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F)).app V ≫
      (totalStackPresheafLift (Pseudofunctor.StrongTrans.id X) F s hs).app V).toFunctor.obj z) =
    z := by
  obtain ⟨x, ⟨t⟩⟩ := z
  obtain ⟨t⟩ := t
  have hseq : t = s ⟨V.as.unop, x⟩ := by
    haveI := hF ⟨V.as.unop, x⟩
    exact Subsingleton.elim _ _
  change (⟨x, ULift.up (Discrete.mk (s ⟨V.as.unop, x⟩))⟩ :
    (totalStack (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F)).obj V) =
    ⟨x, ULift.up (Discrete.mk t)⟩
  rw [← hseq]

/-- The projection composed with the lift of a section of a presheaf with unique
values is the identity. -/
private theorem totalStackProj_vcomp_totalStackPresheafLift_id
    {X : SchPseudofunctor.{u}} (F : X.CoGrothendieckᵒᵖ ⥤ Type u)
    (s : ∀ y : X.CoGrothendieck, F.obj (Opposite.op ((Pseudofunctor.CoGrothendieck.map
      (Pseudofunctor.StrongTrans.id X)).obj y)))
    (hs : ∀ {y' y : X.CoGrothendieck} (f : y' ⟶ y),
      s y' = F.map ((Pseudofunctor.CoGrothendieck.map
        (Pseudofunctor.StrongTrans.id X)).map f).op (s y))
    (hF : ∀ x : X.CoGrothendieck, Unique (F.obj (Opposite.op x))) :
    Pseudofunctor.StrongTrans.vcomp (totalStackProj (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F))
      (totalStackPresheafLift (Pseudofunctor.StrongTrans.id X) F s hs) =
    Pseudofunctor.StrongTrans.id _ := by
  let invTrans : Pseudofunctor.StrongTrans X
      (totalStack (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F)) :=
    totalStackPresheafLift (Pseudofunctor.StrongTrans.id X) F s hs
  change Pseudofunctor.StrongTrans.vcomp
    (totalStackProj (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F)) invTrans =
    Pseudofunctor.StrongTrans.id _
  refine HodgeAtoms.cat_strongTrans_ext ?_ ?_
  · intro V
    apply Cat.Hom.ext
    refine Functor.hext
      (fun z => totalStackPresheafLift_id_objEq F s hs hF V z) (fun z z' f => ?_)
    refine totalStack_hom_heq_of_base_heq F
      (totalStackPresheafLift_id_objEq F s hs hF V z)
      (totalStackPresheafLift_id_objEq F s hs hF V z') _ _ ?_
    exact HEq.rfl
  · intro a b u z
    refine totalStack_hom_heq_of_base_heq F ?_ ?_ _ _ ?_
    · exact totalStackPresheafLift_id_objEq F s hs hF b _
    · exact congrArg ((totalStack (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F)).map u).toFunctor.obj
        (totalStackPresheafLift_id_objEq F s hs hF a z)
    · have hbφ : ((invTrans.app b).toFunctor.map
          (((totalStackProj (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F)).naturality u).hom.toNatTrans.app z)).base =
          𝟙 _ := rfl
      have hbψ : ((invTrans.naturality u).hom.toNatTrans.app
          (((totalStackProj (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F)).app a).toFunctor.obj z)).base =
          𝟙 _ := by
        show (Cat.Hom.toNatIso
          ((Pseudofunctor.StrongTrans.id X).naturality u)).hom.app _ = 𝟙 _
        rw [Cat.Hom.toNatIso_hom]
        exact Pseudofunctor.StrongTrans.id_naturality_hom_app u _
      have hR : ((Pseudofunctor.StrongTrans.id
          (totalStack (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F))).naturality u).hom.toNatTrans.app z =
          𝟙 _ :=
        Pseudofunctor.StrongTrans.id_naturality_hom_app u z
      have hLbase : (((Pseudofunctor.StrongTrans.vcomp
          (totalStackProj (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F)) invTrans).naturality u).hom.toNatTrans.app z).base =
          𝟙 _ := by
        change ((((totalStackProj (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F)) ≫
          invTrans).naturality u).hom.toNatTrans.app z).base = 𝟙 _
        rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
        show ((invTrans.app b).toFunctor.map
            (((totalStackProj (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F)).naturality u).hom.toNatTrans.app z)).base ≫
          ((invTrans.naturality u).hom.toNatTrans.app
            (((totalStackProj (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F)).app a).toFunctor.obj z)).base = 𝟙 _
        rw [hbφ, hbψ]
        exact Category.comp_id _
      have hRbase : (((Pseudofunctor.StrongTrans.id
          (totalStack (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F))).naturality u).hom.toNatTrans.app z).base =
          𝟙 _ :=
        congrArg Pseudofunctor.CoGrothendieck.Hom.base hR
      exact (heq_of_eq hLbase).trans (heq_of_eq hRbase).symm

/-- The lift of a section composed with the projection is the identity. -/
private theorem totalStackPresheafLift_id_vcomp_proj
    {X : SchPseudofunctor.{u}} (F : X.CoGrothendieckᵒᵖ ⥤ Type u)
    (s : ∀ y : X.CoGrothendieck, F.obj (Opposite.op ((Pseudofunctor.CoGrothendieck.map
      (Pseudofunctor.StrongTrans.id X)).obj y)))
    (hs : ∀ {y' y : X.CoGrothendieck} (f : y' ⟶ y),
      s y' = F.map ((Pseudofunctor.CoGrothendieck.map
        (Pseudofunctor.StrongTrans.id X)).map f).op (s y)) :
    Pseudofunctor.StrongTrans.vcomp
      (totalStackPresheafLift (Pseudofunctor.StrongTrans.id X) F s hs)
      (totalStackProj (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F)) =
    Pseudofunctor.StrongTrans.id _ := by
  let invTrans : Pseudofunctor.StrongTrans X
      (totalStack (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F)) :=
    totalStackPresheafLift (Pseudofunctor.StrongTrans.id X) F s hs
  change Pseudofunctor.StrongTrans.vcomp invTrans
    (totalStackProj (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F)) =
    Pseudofunctor.StrongTrans.id _
  refine HodgeAtoms.cat_strongTrans_ext ?_ ?_
  · intro V
    apply Cat.Hom.ext
    refine Functor.hext (fun x => rfl) (fun x y f => HEq.rfl)
  · intro a b u x
    refine heq_of_eq ?_
    change ((invTrans ≫ totalStackProj (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F)).naturality u).hom.toNatTrans.app x = _
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
    have h1 : ((totalStackProj (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F)).app b).toFunctor.map
        ((invTrans.naturality u).hom.toNatTrans.app x) = 𝟙 _ := by
      have hb : ((invTrans.naturality u).hom.toNatTrans.app x).base = 𝟙 _ := by
        show (Cat.Hom.toNatIso
          ((Pseudofunctor.StrongTrans.id X).naturality u)).hom.app x = 𝟙 _
        rw [Cat.Hom.toNatIso_hom]
        exact Pseudofunctor.StrongTrans.id_naturality_hom_app u x
      exact hb
    have h2 : ((totalStackProj (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F)).naturality u).hom.toNatTrans.app
        ((invTrans.app a).toFunctor.obj x) = 𝟙 _ := by
      rfl
    rw [h1, h2]
    have h3 : ((Pseudofunctor.StrongTrans.id X).naturality u).hom.toNatTrans.app x =
        𝟙 _ :=
      Pseudofunctor.StrongTrans.id_naturality_hom_app u x
    rw [h3]
    exact Category.comp_id _

/-- For a rank-one étale module `F`, the stack projective bundle `P_Y(F) → Y` is an isomorphism. -/
@[blueprint "stack_projective_bundle_rank_one_isIso"]
theorem stackProjectiveBundle_rank_one_isIso
    {S : Scheme.{u}} {Y : StackOver S} (hY : IsDeligneMumford Y.X)
    (F : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    (hF : EtaleModuleHasRank F 1) :
    IsIso (stackProjectiveBundleProj Y hY F hF).left := by
  -- Step 1: every scheme test projective bundle has iso projection (rank one).
  have hPBiso : ∀ x : Y.X.toSchPseudofunctor.CoGrothendieck,
      IsIso (projectiveBundleTestDual hY F hF x).obj.projectiveBundleπ := by
    intro x
    let M := projectiveBundleTestModule hY F hF (projectiveBundlePoint x)
    let D := projectiveBundleTestDual hY F hF x
    have hM : ∀ t, M.rank t = 1 :=
      (FiniteLocallyFreeSheaf.isConstantRank_iff M 1).mp
        (projectiveBundleTestModule_isConstantRank hY F hF (projectiveBundlePoint x))
    have hD : ∀ t, D.rank t = 1 := by
      intro t
      show M.dual.rank t = 1
      rw [FiniteLocallyFreeSheaf.rank_dual_apply]
      exact hM t
    have hDinv : SheafOfModules.isInvertible x.base D.obj :=
      (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one D).2 hD
    let L : InvertibleSheaf x.base := ⟨D.obj, hDinv⟩
    exact HodgeAtoms.invertibleSheaf_projectiveBundleπ_isIso L
  -- Step 2: hence each section set is a singleton (unique section = inverse of π).
  have hUnique : ∀ x : Y.X.toSchPseudofunctor.CoGrothendieck,
      Unique ((stackProjectiveBundleSections hY F hF).obj (Opposite.op x)) := by
    intro x
    haveI := hPBiso x
    change Unique {s : x.base ⟶ (projectiveBundleTestDual hY F hF x).obj.projectiveBundle //
      s ≫ (projectiveBundleTestDual hY F hF x).obj.projectiveBundleπ = 𝟙 x.base}
    refine ⟨⟨⟨inv (projectiveBundleTestDual hY F hF x).obj.projectiveBundleπ,
      IsIso.inv_hom_id _⟩⟩, ?_⟩
    intro s
    apply Subtype.ext
    have h : s.val ≫ ((projectiveBundleTestDual hY F hF x).obj.projectiveBundleπ ≫
        inv (projectiveBundleTestDual hY F hF x).obj.projectiveBundleπ) =
        inv (projectiveBundleTestDual hY F hF x).obj.projectiveBundleπ := by
      rw [← Category.assoc, s.property, Category.id_comp]
    rw [IsIso.hom_inv_id, Category.comp_id] at h
    exact h
  -- Step 3: the unique sections give a lift `Y ⟶ P_Y(F)`, a strict inverse to the projection.
  let Sec := stackProjectiveBundleSections hY F hF
  let sSec : ∀ y : Y.X.toSchPseudofunctor.CoGrothendieck,
      Sec.obj (Opposite.op ((Pseudofunctor.CoGrothendieck.map
        (Pseudofunctor.StrongTrans.id Y.X.toSchPseudofunctor)).obj y)) :=
    fun y => (hUnique _).default
  have hsSec : ∀ {y' y : Y.X.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      sSec y' = Sec.map ((Pseudofunctor.CoGrothendieck.map
        (Pseudofunctor.StrongTrans.id Y.X.toSchPseudofunctor)).map f).op (sSec y) := by
    intro y' y f
    haveI := hUnique ((Pseudofunctor.CoGrothendieck.map
      (Pseudofunctor.StrongTrans.id Y.X.toSchPseudofunctor)).obj y')
    exact Subsingleton.elim _ _
  let invTrans : Pseudofunctor.StrongTrans Y.X.toSchPseudofunctor
      (totalStack (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Sec)) :=
    totalStackPresheafLift (Pseudofunctor.StrongTrans.id Y.X.toSchPseudofunctor) Sec sSec hsSec
  refine ⟨⟨invTrans, ?_, ?_⟩⟩
  · exact totalStackProj_vcomp_totalStackPresheafLift_id Sec sSec hsSec hUnique
  · exact totalStackPresheafLift_id_vcomp_proj Sec sSec hsSec

end HodgeAtoms.Stack
