module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.structure_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.biprod_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.piece_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.unit_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.piece_comparison
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.triangulatedness

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)

private theorem trans_whisker_refl {B : Type*} [Bicategory B] {a b c : B} {f : a ⟶ c} {g : a ⟶ b}
    {h : b ⟶ c} (κ : f ≅ g ≫ h) : κ ≪≫ Bicategory.whiskerRightIso (Iso.refl g) h = κ := by
  apply Iso.ext
  simp

private theorem refl_whisker_trans {B : Type*} [Bicategory B] {a b c : B} {f : a ⟶ c} {g : a ⟶ b}
    {h : b ⟶ c} (κ : g ≫ h ≅ f) : κ = Bicategory.whiskerRightIso (Iso.refl g) h ≪≫ κ := by
  apply Iso.ext
  simp

private theorem whisker_cancel {B : Type*} [Bicategory B] {a b c : B} {f : a ⟶ c} {g g' : a ⟶ b}
    {h : b ⟶ c} {p q : a ⟶ c} (κ : f ≅ g ≫ h) (x : f ≅ p) (y : p ≅ q) (w : q ≅ g' ≫ h) (ν : g' ≅ g)
    (e : x ≪≫ y ≪≫ w ≪≫ Bicategory.whiskerRightIso ν h = κ) :
    κ ≪≫ Bicategory.whiskerRightIso ν.symm h = x ≪≫ y ≪≫ w := by
  rw [← e]
  apply Iso.ext
  simp

/-- There is at most one 2-cell between two maps from a stack to a scheme. -/
private theorem subsingleton_cell {M : StackInGroupoids.{0}} {T : Scheme.{0}}
    (η θ : M.toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor) : Subsingleton (η ⟶ θ) := by
  refine ⟨fun m n => ?_⟩
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro b
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  obtain ⟨b⟩ := b
  exact (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
    (T := b.unop) (F := yoneda.obj T)
    (M := (η.app (.mk b)).toFunctor.obj x) (N := (θ.app (.mk b)).toFunctor.obj x)).elim _ _

/-- **The normalization triangle for a family of maps.** Let the curves `π : U ⟶ M` consist of two
closed pieces `L` and `R` meeting in a section, let `F` be a map from `U` to a scheme `Y` with restrictions
`FL` and `FR` and value `u` at the section, and let `Z` be a vector bundle on `Y`. The sections of
`F^* Z` on `U`, their restrictions to the two pieces, and the difference of the two values at the
section form a distinguished triangle. -/
theorem mapRestriction_triangle {U M L R : StackInGroupoids.{0}} {Y : Scheme.{0}}
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M) (hL : IsDeligneMumford L)
    (hR : IsDeligneMumford R) (π : StackInGroupoids.Hom U M) (πL : StackInGroupoids.Hom L M)
    (πR : StackInGroupoids.Hom R M) (l : StackInGroupoids.Hom L U) (r : StackInGroupoids.Hom R U)
    (s : StackInGroupoids.Hom M L) (t : StackInGroupoids.Hom M R)
    (cL : Cell(L, M; πL, l.vcomp π)) (cR : Cell(R, M; πR, r.vcomp π))
    (cs : Cell(M, M; Pseudofunctor.StrongTrans.id M.toSchPseudofunctor, s.vcomp πL))
    (ct : Cell(M, M; Pseudofunctor.StrongTrans.id M.toSchPseudofunctor, t.vcomp πR))
    (ν : Cell(M, U; t.vcomp r, s.vcomp l))
    (_ : ct ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) t cR ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) t r π).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ν π =
      cs ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s cL ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) s l π).symm)
    (_ : HodgeAtoms.Stack.IsClosedImmersion l) (_ : HodgeAtoms.Stack.IsClosedImmersion r)
    (_ : HodgeAtoms.Stack.IsClosedImmersion (s.vcomp l)) (_ : FunctionsGlue hU hL hR hM l r (s.vcomp l))
    (F : StackInGroupoids.Hom U (schemeStack Y)) {FL : StackInGroupoids.Hom L (schemeStack Y)}
    {FR : StackInGroupoids.Hom R (schemeStack Y)} {u : StackInGroupoids.Hom M (schemeStack Y)}
    (εL : Cell(L, schemeStack Y; l.vcomp F, FL)) (εR : Cell(R, schemeStack Y; r.vcomp F, FR))
    (eL : Cell(M, schemeStack Y; s.vcomp FL, u)) (eR : Cell(M, schemeStack Y; t.vcomp FR, u))
    {Z : D[schemeStack Y]} (_ : IsBundleComplex Z) :
    ∃ δ, Triangle.mk
      (biprod.lift (mapRestriction hM hU hL (SDM Y) π F l cL εL Z)
        (mapRestriction hM hU hR (SDM Y) π F r cR εR Z))
      (biprod.desc (mapValue hM hL (SDM Y) πL FL s cs eL Z)
        (-(mapValue hM hR (SDM Y) πR FR t ct eR Z))) δ ∈ distTriang _ := by
  rename_i hcompat hl hr hz hg hZ
  let κ := cs ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s cL ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) s l π).symm
  let θ : Cell(M, schemeStack Y; (s.vcomp l).vcomp F, u) :=
    Bicategory.associator (B := SchPseudofunctor.{0}) s l F ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s εL ≪≫ eL
  obtain ⟨kL, ζL, uL, rL, vL⟩ := exists_piece_comparison hM hU hL (SDM Y) π F l cL εL s cs eL
    (s.vcomp l) (Iso.refl _) κ (trans_whisker_refl (B := SchPseudofunctor.{0}) κ) θ (refl_whisker_trans (B := SchPseudofunctor.{0}) θ) Z
  obtain ⟨kR, ζR, uR, rR, vR⟩ := exists_piece_comparison hM hU hR (SDM Y) π F r cR εR t ct eR
    (s.vcomp l) ν.symm κ
    (whisker_cancel (B := SchPseudofunctor.{0}) κ ct
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) t cR)
      (Bicategory.associator (B := SchPseudofunctor.{0}) t r π).symm ν hcompat) θ
    (Iso.ext ((subsingleton_cell _ _).elim _ _)) Z
  obtain ⟨δ, hδ⟩ := exists_unit_triangle hU hL hR hM (SDM Y) F l r (s.vcomp l) hl hr hz hg εL εR θ
    hZ ζL ζR uL uR
  obtain ⟨hAdd, hDer, hTri⟩ := unboundedTotalDirectImage_isTriangulated
    (inducedEtaleRingedToposMorphism π hM hU)
  let := hAdd
  let := hDer
  let : (R*(π,hM,hU)).CommShift ℤ :=
    Functor.IsRightDerivedFunctor.commShift
      (((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism π hM hU)).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).totalRightDerived DerivedCategory.Q
        (HomologicalComplex.quasiIso (DifferentialStackModules U) (ComplexShape.up ℤ)))
      (((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism π hM hU)).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
        (HomologicalComplex.quasiIso (DifferentialStackModules U) (ComplexShape.up ℤ)))
      (HomologicalComplex.quasiIso (DifferentialStackModules U) (ComplexShape.up ℤ)) ℤ
  have : (R*(π,hM,hU)).IsTriangulated := ⟨fun T hT => hTri.map_distinguished T hT⟩
  have : (R*(π,hM,hU)).Additive := inferInstance
  have := sectionValue_isIso hM hU π (s.vcomp l) κ ((dmStackDerivedPullback u (SDM Y) hM).obj Z)
  refine exists_biprod_triangle (R*(π,hM,hU)) ⟨_, hTri.map_distinguished _ hδ⟩ (Iso.refl _) kL kR
    (asIso (sectionValue hM hU π (s.vcomp l) κ _)) ?_ ?_ vL ?_
  · exact rL.trans (Category.id_comp _).symm
  · exact rR.trans (Category.id_comp _).symm
  · rw [Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg]
    exact congrArg Neg.neg vR

end HodgeAtoms.Stack
