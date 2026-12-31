module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.etale_object_factor_open_immersion_base_change_etale
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.etale_object_factor_open_immersion_base_change_equivalence
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.etale_object_factor_open_immersion_lift_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Factorization of an étale chart of `Y` through a representable open immersion: let `j : V ⟶ Y`
be a representable open immersion of stacks in groupoids and `jPts : |V| → |Y|` a map of point
spaces compatible with `pointOfScheme` along `j`. If `U` is an étale object of `Y` all of whose
scheme points lie in a subset `B` of the range of `jPts`, then `U` factors through `j`: there is
an étale object `U'` of `V` whose induced étale object of `Y` (via composition with `j`) admits a
morphism of étale objects `e` to `U` whose underlying map of algebraic spaces is an isomorphism,
and the scheme points of `U'` all map under `jPts` into `B`. -/
@[blueprint "etale_object_factor_open_immersion"]
theorem etale_object_factor_open_immersion
    {Y V : StackInGroupoids.{u}}
    (j : StackInGroupoids.Hom V Y)
    (hj : representableOpenImmersion Y.toSchPseudofunctor V.toSchPseudofunctor j)
    (jPts : dmFiniteTypeProperStacks.points V → dmFiniteTypeProperStacks.points Y)
    (hjPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) V) (s : T),
      jPts (dmFiniteTypeProperStacks.pointOfScheme V T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t j) s)
    (B : Set (dmFiniteTypeProperStacks.points Y))
    (hBV : B ⊆ Set.range jPts)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (hU : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ U.V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme Y T
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) U.v) t ∈ B) :
    ∃ (U' : AlgebraicSpaceEtaleObject V.toSchPseudofunctor)
      (h_et : IsRepresentableWith (HoldsViaSome @Etale)
        (Pseudofunctor.StrongTrans.vcomp U'.v j))
      (e : EtaleSiteHom ⟨U'.V, Pseudofunctor.StrongTrans.vcomp U'.v j, h_et⟩ U)
      (heφ : IsIso e.φ),
      ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ U'.V) (t : T),
        jPts (dmFiniteTypeProperStacks.pointOfScheme V T
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) U'.v) t) ∈ B := by
  have hπ2etale := etaleBaseChange_snd_representableEtale j U
  have hπ1eq := algSpaceBaseChange_fst_equivalence_of_points j hj jPts hjPtsEq B hBV U.V U.v hU
  obtain ⟨v', hIso, hv'etale, hcompEtale⟩ :=
    liftEtale_of_baseChange_equivalence j U hπ1eq hπ2etale
  let U' : AlgebraicSpaceEtaleObject V.toSchPseudofunctor := ⟨U.V, v', hv'etale⟩
  have h_U'_v : U'.v = v' := rfl
  have h_U'_V : U'.V = U.V := rfl
  refine ⟨U', hcompEtale, ?_, ?_, ?_⟩
  · let Uv' : (Pseudofunctor.ofPresheaf U.V.obj ⟶ Y.toSchPseudofunctor) := U.v
    let h2 : (CategoryTheory.Pseudofunctor.ofPresheafMap (𝟙 U.V.obj) ≫ Uv') ≅ Uv' :=
      Bicategory.whiskerRightIso
        (CategoryTheory.Pseudofunctor.ofPresheafMapId U.V.obj) Uv' ≪≫
        Bicategory.leftUnitor Uv'
    let iso' : @Iso ((ofAlgSpace U'.V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor) _
        (Pseudofunctor.StrongTrans.vcomp U'.v j)
        (CategoryTheory.Pseudofunctor.ofPresheafMap (𝟙 U.V.obj) ≫ U.v) :=
      hIso ≪≫ h2.symm
    exact ⟨𝟙 U.V, iso'⟩
  · change IsIso (𝟙 U.V)
    infer_instance
  · intro T g t
    rw [hjPtsEq T (Pseudofunctor.StrongTrans.vcomp
      (HodgeAtoms.Stack.ofPresheafHom g.hom) U'.v) t]
    have ofObj_iso : ∀ {z z' : Y.toSchPseudofunctor.obj (.mk (op T))}
        (i : z ≅ z'), StackPoints.ofObj z t = StackPoints.ofObj z' t := by
      intro z z' i
      apply Quot.sound
      exact ⟨Spec (T.residueField t), ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _,
        ⟨(Y.toSchPseudofunctor.map (𝟙 (Spec (T.residueField t))).op.toLoc).toFunctor.mapIso
          ((Y.toSchPseudofunctor.map (T.fromSpecResidueField t).op.toLoc).toFunctor.mapIso i)⟩⟩
    have hpoint : dmFiniteTypeProperStacks.pointOfScheme Y T
        (Pseudofunctor.StrongTrans.vcomp
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) U'.v) j) t =
        dmFiniteTypeProperStacks.pointOfScheme Y T
          (Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom g.hom) U.v) t :=
      ofObj_iso ((Cat.Hom.toNatIso
        (Pseudofunctor.StrongTrans.isoApp
          (Pseudofunctor.StrongTrans.associator
            (HodgeAtoms.Stack.ofPresheafHom g.hom) U'.v j ≪≫
            Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom g.hom) hIso)
          ⟨op T⟩)).app
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))
    rw [hpoint]
    exact hU T g t

end HodgeAtoms.Stack
