module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
import HodgeAtoms.Nodes.«def».chow.bundle_space_rep_bridge
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.proper_space_hom_comp_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_space_algebraic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Over any base scheme `B` in universe `u`, the total space of a rank-`r` algebraic vector
bundle over a separated finite-type Deligne–Mumford stack is again separated finite-type
Deligne–Mumford. -/
@[blueprint "eg_pair_bundle_over_field"]
theorem bundleTotalSpace_isSeparatedDMFiniteType_overBase
    {B : Scheme.{u}} (X : StackOver B)
    (hX : IsSeparatedDMFiniteType X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E) :
    IsSeparatedDMFiniteType (bundleTotalSpace hX.1 bundle) := by
  let eqToBicatEquiv : ∀ {F G : SchPseudofunctor.{u}}, F = G → Bicategory.Equivalence F G :=
    fun h => h ▸ Bicategory.Equivalence.mkOfAdjointifyCounit (λ_ (𝟙 _)).symm (λ_ (𝟙 _))
  have eqToBicatEquiv_apply : ∀ {P Q : Scheme.{u}ᵒᵖ ⥤ Type u} (h : P = Q)
      (S : Scheme.{u}) (u₀ : P.obj (op S)),
      ((eqToBicatEquiv (congrArg CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} h)).hom.app
        ⟨op S⟩).toFunctor.obj ⟨⟨u₀⟩⟩ = ⟨⟨(eqToHom h).app (op S) u₀⟩⟩ := by
    intro P Q h S u₀
    subst h
    rfl
  have hAlgV : IsAlgebraicStack bundle.total := bundle.total_is_dm.isAlgebraicStack
  refine ⟨bundle.total_is_dm, ?_, ?_⟩
  · refine ⟨hAlgV, fun T a b hstr R => ?_⟩
    let a' : StackInGroupoids.Hom (schemeStack T) X.X := a.vcomp bundle.proj
    let b' : StackInGroupoids.Hom (schemeStack T) X.X := b.vcomp bundle.proj
    have hstr' : X.str ((a'.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) =
        X.str ((b'.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) := hstr
    obtain ⟨R', -⟩ := (hX.2.1.1.diagonal T a').2.2 T b'
    have hR'_prop : IsProperHom R'.isomToBase := hX.2.1.2 T a' b' hstr' R'
    obtain ⟨i, hi_CI, hi_base⟩ :=
      bundle_isomSpace_closedImmersion bundle.toBundleTotalGeography a b R R'
    have hProp : IsProperHom (i ≫ R'.isomToBase) :=
      isProperHom_comp_closedImmersion i R'.isomToBase
        (relativeDiagonalTest_isomSpace_algebraic R)
        (relativeDiagonalTest_isomSpace_algebraic R') hi_CI hR'_prop
    exact hi_base ▸ hProp
  · obtain ⟨_, A, hqcA, hlftA⟩ := hX.2.2
    let x_A : Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor :=
      ⟨A.U, (A.map.app ⟨op A.U⟩).toFunctor.obj ⟨⟨𝟙 A.U⟩⟩⟩
    let YObj := (MorphismProperty.Over.forget _ _ A.U).obj
      ((totalSpaceScheme A.U).obj (E.pullback x_A))
    obtain ⟨R, hSpace, hBase⟩ := bundle_spaceRep bundle.toBundleTotalGeography A.U A.map
    let p0 : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).StrongTrans
        bundle.total.toSchPseudofunctor :=
      R.bicategoricalEquivalence.hom.vcomp
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} bundle.proj A.map)
    let eB : Bicategory.Equivalence (schemeStack YObj.left).toSchPseudofunctor
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space) :=
      eqToBicatEquiv (congrArg (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}) hSpace.symm)
    let p' : (schemeStack YObj.left).toSchPseudofunctor.StrongTrans
        bundle.total.toSchPseudofunctor :=
      eB.hom.vcomp p0
    have hSmP' : IsRepresentableWith (HoldsViaSome @Smooth) p' :=
      IsRepresentableWith.comp_equivalence eB
        (R.firstProjection_isRepresentableWith bundle.total.isGroupoid A.isSmooth)
    have hSurjP' : IsRepresentableWith (HoldsViaSome @Surjective) p' :=
      IsRepresentableWith.comp_equivalence eB
        (R.firstProjection_isRepresentableWith bundle.total.isGroupoid A.isSurjective)
    let A' : SmoothAtlas bundle.total.toSchPseudofunctor :=
      { U := YObj.left
        map := p'
        isSmooth := hSmP'
        isSurjective := hSurjP' }
    have hatlas : (bundleTotalSpace hX.1 bundle).atlasStr A' = YObj.hom ≫ X.atlasStr A := by
      let u0 : R.space.obj (op YObj.left) :=
        (eqToHom hSpace.symm).app (op YObj.left) (𝟙 YObj.left)
      have heB_obj : (eB.hom.app ⟨op YObj.left⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (YObj.left ⟶ YObj.left)) from ⟨⟨𝟙 YObj.left⟩⟩) =
          ⟨⟨u0⟩⟩ :=
        eqToBicatEquiv_apply hSpace.symm YObj.left (𝟙 YObj.left)
      let z := (R.equiv (op YObj.left)).obj ⟨⟨u0⟩⟩
      have hp'_obj : (p'.app ⟨op YObj.left⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (YObj.left ⟶ YObj.left)) from ⟨⟨𝟙 YObj.left⟩⟩) =
          z.fst := by
        change ((R.equiv (op YObj.left)).obj
          ((eB.hom.app ⟨op YObj.left⟩).toFunctor.obj _)).fst = z.fst
        rw [heB_obj]
      have hstr1 : (bundleTotalSpace hX.1 bundle).atlasStr A' =
          X.str ((A.map.app ⟨op YObj.left⟩).toFunctor.obj z.snd) := by
        change X.str ((bundle.proj.app ⟨op YObj.left⟩).toFunctor.obj
            ((p'.app ⟨op YObj.left⟩).toFunctor.obj _)) = _
        rw [hp'_obj]
        exact hom_eq (yoneda.obj B) ((X.toBase.app ⟨op YObj.left⟩).toFunctor.map z.iso.hom)
      have hz_snd : z.snd.down.as = YObj.hom :=
        congrArg (fun τ => τ.app (op YObj.left) (𝟙 YObj.left)) hBase
      have hnat : X.str ((A.map.app ⟨op YObj.left⟩).toFunctor.obj z.snd) =
          YObj.hom ≫ X.atlasStr A := by
        let hcomp := ((A.map.vcomp X.toBase).naturality YObj.hom.op.toLoc).hom.toNatTrans.app
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)
        have heq := hom_eq (yoneda.obj B) hcomp
        have hsnd_eq : z.snd =
            ((schemeStack A.U).toSchPseudofunctor.map YObj.hom.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩) := by
          apply ULift.ext; apply Discrete.ext
          exact hz_snd.trans (Category.comp_id YObj.hom).symm
        rw [hsnd_eq]
        exact heq
      exact hstr1.trans hnat
    have hAff : IsAffineHom YObj.hom := ((totalSpaceScheme A.U).obj (E.pullback x_A)).prop
    have hSmY : SmoothOfRelativeDimension r YObj.hom :=
      totalSpaceScheme_smoothOfRelativeDimension (E.pullback x_A) (bundle.rank_eq x_A)
    have hSmY' : Smooth YObj.hom := SmoothOfRelativeDimension.smooth r YObj.hom
    have hqcY : QuasiCompact YObj.hom := inferInstance
    have hlftY : LocallyOfFiniteType YObj.hom := inferInstance
    refine ⟨hAlgV, A', ?_, ?_⟩
    · rw [hatlas]
      exact inferInstance
    · rw [hatlas]
      exact inferInstance

end HodgeAtoms.Stack
