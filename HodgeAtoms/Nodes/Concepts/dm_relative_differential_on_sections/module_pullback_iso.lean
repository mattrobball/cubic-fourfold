module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack

universe u

namespace HodgeAtoms

/-- Two left adjoints of one functor give the same adjoint map after the comparison of the left
adjoints. -/
private theorem homEquiv_leftAdjointUniq_inv_comp {C D : Type*} [Category C] [Category D]
    {F F' : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (adj' : F' ⊣ G) (X : C) (Y : D)
    (f : F.obj X ⟶ Y) :
    adj'.homEquiv X Y ((adj.leftAdjointUniq adj').inv.app X ≫ f) = adj.homEquiv X Y f := by
  simp only [Adjunction.homEquiv_unit, ← Adjunction.unit_leftAdjointUniq_hom_app adj adj',
    G.map_comp, Category.assoc]
  rw [← G.map_comp_assoc, Iso.hom_inv_id_app, G.map_id, Category.id_comp]

/-- A base change isomorphism of relative differentials which is characterized on sections is
an isomorphism out of the module pullback along the induced morphism, taking the pulled back
differential of a function at a point to the differential of the pulled back function. -/
theorem dmRelativeDifferentialOnSections_exists_modulePullbackIso
    {X Y X' Y' : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hX' : IsDeligneMumford X') (hY' : IsDeligneMumford Y')
    (p : StackInGroupoids.Hom Y X) (p' : StackInGroupoids.Hom Y' X')
    (g : StackInGroupoids.Hom Y' Y)
    (e : (dmModulePullback g hY hY').obj
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).1 ≅
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).1)
    (h : DmRelativeDifferentialOnSections hX hY hX' hY' p p' g e.hom) :
    ∃ E : (CategoryTheory.Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor)
          (structureSheafCommRing Y'.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism g hY hY')).obj
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).1 ≅
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).1,
      ∀ (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
        (U : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor)
        (x : ((inducedEtaleRingedToposMorphism g hY hY').geometric.L.obj
          ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
            (yoneda.obj V))).obj.obj (op U))
        (b : (structureSheafCommRing Y.toSchPseudofunctor).obj.obj (op V)),
        (E.hom.val.app (op U)).hom
            (modulePullbackPointValue (inducedEtaleRingedToposMorphism g hY hY')
              (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).1 x
              ((sheafDifferentialPair
                (inducedEtaleRingedToposMorphism p hX hY).structureMap).2.d b)) =
          (sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).2.d
            (cotangentPulledBackRingSections
              (inducedEtaleRingedToposMorphism g hY hY').geometric
              (inducedEtaleRingedToposMorphism g hY hY').structureMap x b) := by
  let adj := CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction
    (structureSheafCommRing Y.toSchPseudofunctor)
    (structureSheafCommRing Y'.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism g hY hY')
  let θ := (dmModulePullbackAdj g hY hY').leftAdjointUniq adj
  let Ω := sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap
  refine ⟨(θ.app Ω.1).symm ≪≫ e, fun V U x b => ?_⟩
  have h2 := homEquiv_leftAdjointUniq_inv_comp (dmModulePullbackAdj g hY hY') adj Ω.1 _ e.hom
  have h3 := evaluateDirectImageSection_homEquiv (inducedEtaleRingedToposMorphism g hY hY') Ω.1 _
    (θ.inv.app Ω.1 ≫ e.hom) x (Ω.2.d b)
  have h1 := (dmRelativeDifferentialOnSections_iff hX hY hX' hY' p p' g e.hom).1 h V U x b
  have h4 := congrArg (fun t => evaluateDirectImageSection
    (F := (SheafOfModules.toSheaf _ ⋙ sheafCompose (etaleTopology Y'.toSchPseudofunctor)
      (forget AddCommGrpCat.{u + 1})).obj
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).1)
    (inducedEtaleRingedToposMorphism g hY hY').geometric x (t.val.app (op V) (Ω.2.d b))) h2
  exact h3.symm.trans (h4.trans h1)

end HodgeAtoms
