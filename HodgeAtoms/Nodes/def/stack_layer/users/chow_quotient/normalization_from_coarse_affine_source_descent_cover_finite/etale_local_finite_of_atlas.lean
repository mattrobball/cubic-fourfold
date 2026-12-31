module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.atlas_local_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_scheme_base_change
import HodgeAtoms.Nodes.«def».stack_layer.space_representation_iso_over_point
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import Mathlib.AlgebraicGeometry.Morphisms.Finite

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Let `ν : S ⟶ W` be a morphism of stacks whose base change along a representable étale
surjective `p : h_U ⟶ W` is represented over `h_U` by a finite morphism `q : U' ⟶ U`. Then for
every scheme test `t : h_T ⟶ W` and every algebraic-space representation `R_T` of the base change
of `ν` along `t`, every point of `T` has an affine étale neighbourhood `v : V ⟶ T` over which the
pullback of `R_T` is the functor of points of a scheme finite over `V` (namely `U' ×_U V` for a
lift `V ⟶ U` of `t ∘ v` along `p`). -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.etale_local_finite_of_atlas"]
theorem spaceRep_etaleLocal_finite_of_atlas {S W : StackInGroupoids.{u}}
    (ν : StackInGroupoids.Hom S W) {U U' : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W)
    (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (q : U' ⟶ U) (hq : IsFinite q) (R : SpaceRep ν p)
    (hR : Nonempty (Over.mk (yoneda.map q) ≅ Over.mk R.toBase))
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W) (RT : SpaceRep ν t) :
    ∀ e : T, ∃ (V : Scheme.{u}) (v : V ⟶ T),
      IsAffine V ∧ Etale v ∧ e ∈ Set.range v ∧
        ∃ (Z : Scheme.{u}) (f : Z ⟶ V) (iso : yoneda.obj Z ≅ pullback RT.toBase (yoneda.map v)),
          IsFinite f ∧ iso.hom ≫ pullback.snd RT.toBase (yoneda.map v) = yoneda.map f := by
  intro e
  have := hq
  obtain ⟨V, v, u, hV, hv, he, ⟨φ⟩⟩ := exists_affine_etale_lift_through_atlas p hpEt hpSurj t e
  obtain ⟨Ru, ⟨ψu⟩⟩ := exists_spaceRep_schemeStackMap_vcomp ν p R u
  obtain ⟨Rv, ⟨ψv⟩⟩ := exists_spaceRep_schemeStackMap_vcomp ν t RT v
  let P : BaseHomProperty.{u} := fun F T' f => ∃ (Z : Scheme.{u}) (g : Z ⟶ T')
    (iso : yoneda.obj Z ≅ F), IsFinite g ∧ iso.hom ≫ f = yoneda.map g
  have hPu : P Ru.toBase := by
    let O1 : Over.mk (yoneda.map (pullback.snd q u)) ≅
        Over.mk (pullback.snd (yoneda.map q) (yoneda.map u)) :=
      Over.isoMk (PreservesPullback.iso yoneda q u) (by simp)
    let O2 : Over.mk (pullback.snd (yoneda.map q) (yoneda.map u)) ≅
        Over.mk (pullback.snd R.toBase (yoneda.map u)) :=
      (Over.pullback (yoneda.map u)).mapIso hR.some
    let O := O1 ≪≫ O2 ≪≫ ψu.symm
    exact ⟨pullback q u, pullback.snd q u, (Over.forget _).mapIso O, inferInstance,
      Over.w O.hom⟩
  obtain ⟨R'', Z, g, iso, hg, hiso⟩ := SpaceRep.iso_congr_point (P := P) φ.symm Ru hPu
  obtain ⟨ε, hε⟩ := space_representation_iso_over_base Rv R''
  let ε₃ : Rv.space ≅ pullback RT.toBase (yoneda.map v) := (Over.forget _).mapIso ψv
  have hε₃ : ε₃.hom ≫ pullback.snd RT.toBase (yoneda.map v) = Rv.toBase := Over.w ψv.hom
  refine ⟨V, v, hV, hv, he, Z, g, iso ≪≫ ε.symm ≪≫ ε₃, hg, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, hε₃]
  rw [← hε, Iso.inv_hom_id_assoc, hiso]

end HodgeAtoms.Stack
