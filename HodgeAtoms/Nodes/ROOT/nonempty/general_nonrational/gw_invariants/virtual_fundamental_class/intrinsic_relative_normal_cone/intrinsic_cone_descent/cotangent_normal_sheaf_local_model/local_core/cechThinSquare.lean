module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_cech_atlas_source_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public section
namespace HodgeAtoms.Stack.CotangentLocal
open CategoryTheory AlgebraicGeometry Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
universe u
attribute [local instance] CategoryTheory.uliftCategory
local notation "SM" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)
set_option quotPrecheck false in local notation "unitCell" f:arg =>
  (Bicategory.rightUnitor (B := SchPseudofunctor) f).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor) f).symm
attribute [local irreducible] relativeCechDiagram relativeCechAlgebraicSpaceModels strictifyRepresentedDiagram
/-- Changing the underlying stack morphism by an isomorphism and
whiskering the atlas comparison leaves the induced Čech map unchanged. -/
theorem cechAtlasMap_transport {X V : StackInGroupoids.{u}}
    (hX : IsAlgebraicStack X) (hV : IsAlgebraicStack V)
    (A : SmoothAtlas X.toSchPseudofunctor) (D : SmoothAtlas V.toSchPseudofunctor)
    (f f' : V.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (k : D.U ⟶ A.U) (e : SM k ≫ A.map ≅ D.map ≫ f) (α : f ≅ f') :
    let hx := stackIdentity_isRepresentable X
    let hv := stackIdentity_isRepresentable V
    relativeCechSquareSourceMap hX hV (𝟙 _) (𝟙 _) hx hv f f (unitCell f) A D k e =
      relativeCechSquareSourceMap hX hV (𝟙 _) (𝟙 _) hx hv f' f' (unitCell f') A D k
        (e ≪≫ whiskerLeftIso D.map α) := by
  intro hx hv
  obtain ⟨_, v₁⟩ := relativeCechSquareSourceMap_hasPoints hX hV (𝟙 _) (𝟙 _) hx hv f f (unitCell f) A D k e
  obtain ⟨_, v₂⟩ := relativeCechSquareSourceMap_hasPoints hX hV (𝟙 _) (𝟙 _) hx hv f' f' (unitCell f') A D k
    (e ≪≫ whiskerLeftIso D.map α)
  have comm : whiskerRightIso α (𝟙 _) ≪≫ unitCell f' = unitCell f ≪≫ whiskerLeftIso (𝟙 _) α := by
    apply Iso.ext
    exact CategoryTheory.Bicategory.rightUnitor_trans_leftUnitor_symm_naturality α.hom
  have hv' := RelativeDmCotangentPresentationMap.relativeCechSquareHasPoints_whiskerLeft
    (hS := hX) (hS' := hV) (α := α) (β := α) (hcomm := comm) (e := e) v₁
  have key := (relativeCechSquareHasPoints_unique hX hV (𝟙 _) (𝟙 _) hx hv f' f' (unitCell f')
    A D k (e ≪≫ whiskerLeftIso D.map α) hv' v₂).1
  exact key

/-- A commuting square on schemes and their atlas schemes gives a commuting
square of maps of the represented Čech diagrams. -/
theorem cechThinSquare {X U Y V : Scheme.{u}}
    (hX : IsAlgebraicStack (schemeStack X)) (hU : IsAlgebraicStack (schemeStack U))
    (hY : IsAlgebraicStack (schemeStack Y)) (hV : IsAlgebraicStack (schemeStack V))
    (A : SmoothAtlas (schemeStack X).toSchPseudofunctor)
    (B : SmoothAtlas (schemeStack U).toSchPseudofunctor)
    (C : SmoothAtlas (schemeStack Y).toSchPseudofunctor)
    (D : SmoothAtlas (schemeStack V).toSchPseudofunctor)
    (i : U ⟶ X) (j : V ⟶ Y)
    (g : (schemeStack Y).toSchPseudofunctor ⟶ (schemeStack X).toSchPseudofunctor)
    (h : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor)
    (I : B.U ⟶ A.U) (J : D.U ⟶ C.U) (G : C.U ⟶ A.U) (H : D.U ⟶ B.U)
    (ei : SM I ≫ A.map ≅ B.map ≫ SM i) (ej : SM J ≫ C.map ≅ D.map ≫ SM j)
    (eg : SM G ≫ A.map ≅ C.map ≫ g) (eh : SM H ≫ B.map ≅ D.map ≫ h)
    (he : h ≫ SM i ≅ SM j ≫ g) (ha : H ≫ I = J ≫ G) :
    let hx := stackIdentity_isRepresentable (schemeStack X)
    let hu := stackIdentity_isRepresentable (schemeStack U)
    let hy := stackIdentity_isRepresentable (schemeStack Y)
    let hv := stackIdentity_isRepresentable (schemeStack V)
    relativeCechSquareSourceMap hU hV (𝟙 _) (𝟙 _) hu hv h h (unitCell h) B D H eh ≫
      relativeCechSquareSourceMap hX hU (𝟙 _) (𝟙 _) hx hu (SM i) (SM i) (unitCell (SM i)) A B I ei =
    relativeCechSquareSourceMap hY hV (𝟙 _) (𝟙 _) hy hv (SM j) (SM j) (unitCell (SM j)) C D J ej ≫
      relativeCechSquareSourceMap hX hY (𝟙 _) (𝟙 _) hx hy g g (unitCell g) A C G eg := by
  intro hx hu hy hv
  have unique : ∀ (f f' : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack X).toSchPseudofunctor)
      (k k' : D.U ⟶ A.U) (e : SM k ≫ A.map ≅ D.map ≫ f) (e' : SM k' ≫ A.map ≅ D.map ≫ f'),
      (f ≅ f') → k = k' →
      relativeCechSquareSourceMap hX hV (𝟙 _) (𝟙 _) hx hv f f (unitCell f) A D k e =
      relativeCechSquareSourceMap hX hV (𝟙 _) (𝟙 _) hx hv f' f' (unitCell f') A D k' e' := by
    as_aux_lemma =>
      rintro f f' k _ e e' α rfl
      have eq : e' = e ≪≫ whiskerLeftIso D.map α := by
        apply Iso.ext
        ext T x
        have thin : Quiver.IsThin ((schemeStack X).toSchPseudofunctor.obj T) :=
          fun (a b : ULift.{u+1} (Discrete ((yoneda.obj X).obj T.as))) => inferInstanceAs (Subsingleton (a ⟶ b))
        exact (thin _ _).elim _ _
      subst e'
      exact cechAtlasMap_transport hX hV A D f f' k e α
  have h₁ := relativeCechAtlasSource_paste hX hU hV (SM i) h A B D ei eh
    (m := H ≫ I) _ (eqToIso (schemeStackMap_comp_eq H I)) rfl
  have h₂ := relativeCechAtlasSource_paste hX hY hV g (SM j) A C D eg ej
    (m := J ≫ G) _ (eqToIso (schemeStackMap_comp_eq J G)) rfl
  exact h₁.symm.trans ((unique _ _ _ _ _ _ he ha).trans h₂)
end HodgeAtoms.Stack.CotangentLocal
