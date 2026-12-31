module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_local_cover_lifting.etale_comp_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u v w

/-- Send an étale neighborhood of a scheme to its chart over a fixed object of a diagram
of algebraic spaces on the opposite of any category, using a fixed étale map from the
scheme to that object. -/
@[blueprint "relativeCechTotalSite_chartNeighborhoodFunctor", expose]
def relativeCechTotalSite_chartNeighborhoodFunctor
    {I : Type v} [Category.{w} I] (D : Iᵒᵖ ⥤ AlgSpace.{u}) (n : Iᵒᵖ)
    (T : Scheme.{u}) (φ : AlgSpace.ofScheme.obj T ⟶ D.obj n)
    (hφ : IsEtaleSpaceHom φ) :
    T.Etale ⥤ SimplicialSpaceEtaleSite D where
  obj Z := by
    have hq : HoldsViaSome @Etale (yoneda.map Z.hom) :=
      ⟨⟨Z.left, 𝟙 _, .of_isIso _⟩, by simpa using Z.prop⟩
    have hId : EtaleAtlas (yoneda.map (𝟙 T)) :=
      (etaleAtlas_yoneda_map_iff (𝟙 T)).2 ⟨inferInstance, inferInstance⟩
    have hZ : IsEtaleSpaceHom (AlgSpace.ofScheme.map Z.hom) := by
      convert isEtaleSpaceHom_comp_etaleAtlas
        (S := AlgSpace.ofScheme.obj Z.left) (C := AlgSpace.ofScheme.obj T) (T := T)
        (yoneda.map Z.hom) hq (yoneda.map (𝟙 T)) hId using 1 <;> rfl
    exact ⟨⟨AlgSpace.ofScheme.obj Z.left, n,
      AlgSpace.ofScheme.map Z.hom ≫ φ⟩, isEtaleSpaceHom_comp _ _ hZ hφ⟩
  map {Z Z'} g := ObjectProperty.homMk {
    left := AlgSpace.ofScheme.map g.left
    right := 𝟙 n
    w := by
      have hright : (Functor.fromPUnit T).map g.right = 𝟙 T := rfl
      have hg : g.left ≫ Z'.hom = Z.hom := by
        simpa [Functor.id_map, hright] using g.w
      rw [D.map_id]
      simp only [Category.comp_id]
      simpa only [Functor.id_map, Functor.map_comp, Category.assoc] using
        congrArg (fun h => AlgSpace.ofScheme.map h ≫ φ) hg
  }
  map_id Z := by
    apply ObjectProperty.hom_ext
    apply Comma.hom_ext
    · change AlgSpace.ofScheme.map (𝟙 Z.left) = 𝟙 _
      simp
    · simp
  map_comp g h := by
    apply ObjectProperty.hom_ext
    apply Comma.hom_ext
    · change AlgSpace.ofScheme.map (g.left ≫ h.left) =
        AlgSpace.ofScheme.map g.left ≫ AlgSpace.ofScheme.map h.left
      simp
    · simp

end HodgeAtoms.Stack
