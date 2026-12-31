module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsMonomialNormalized
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial_sections.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusAffineEvaluation.group_product_chart
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusModuleProjectionCanonicalIsIso.monomial_chart_basis
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.chart_adjoint_scalar_sums
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear

/-!
# Sections of `p_* p^* H` over an affine chart are Laurent polynomials in sections of `H`

Here `p` is the projection from the product of a split torus with a Deligne-Mumford stack.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- The value over a chart of multiplication by a Laurent monomial is the class of a function on
the chart, which on a scheme point `j` is the pullback of the monomial along the torus coordinate
of `j`. -/
private theorem exists_monomial_chart_function {S : Scheme.{u}} {r : ℕ} (Y : StackOver S)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r))
    (W : AlgebraicSpaceEtaleObject (groupSchemeActionProduct
      (splitTorusOver S (ULift.{u} (Fin r))).X Y).X.toSchPseudofunctor) :
    ∃ b : globalFunctions W.V.obj,
      (∀ j : W.V.obj.Elements, b.val j =
        (Scheme.Γ.map (show j.1.unop ⟶ (splitTorusOver S (ULift.{u} (Fin r))).X.left from
          ((W.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2))).fst.down.as).op)
            (splitTorusMonomial S (fun j : Fin r => χ.toAdd j))) ∧
      chartRingSection _ W b =
        (splitTorusMonomialMultiplication Y χ).val.app (op W)
          (show (ringCatSheaf (structureSheafCommRing (groupSchemeActionProduct
            (splitTorusOver S (ULift.{u} (Fin r))).X Y).X.toSchPseudofunctor)).obj.obj (op W)
              from 1) := by
  obtain ⟨b, hb, hb'⟩ := splitTorusMonomialMultiplication_spec Y (fun j => χ.toAdd j)
  refine ⟨b.val (op W), hb W, ?_⟩
  refine (chartRingSection_eq _ W _).trans ((hb' (op W)).symm.trans ?_)
  exact SheafOfModules.unitHomEquiv_apply_coe _ _ _

/-- There is a cartesian section pair from an affine étale chart of `Y` to `V` such that the values
at `1` of the endomorphisms `τ i` of the structure sheaf of `Y` over that chart are functions which
form a basis of the functions on the chart over the functions on `V`. -/
private def HasBasisChart {X Y : StackInGroupoids.{u}} (f : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) {I : Type (u + 1)}
    (τ : I → (𝟙_ (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))) ⟶
      𝟙_ (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))))) : Prop :=
  ∃ W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor, IsAffineEtaleObject W ∧
    ∃ s : (sectionPairPresheaf f V hX hY).obj (op W),
      (∀ T : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
        Function.Bijective (fun a : T ⟶ W => (sectionPairPresheaf f V hX hY).map a.op s)) ∧
      ∃ b : I → globalFunctions W.V.obj,
        (∀ i, chartRingSection Y W (b i) =
          (show (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)).obj.obj (op W) from
            (τ i).val.app (op W) (show (ringCatSheaf (structureSheafCommRing
              Y.toSchPseudofunctor)).obj.obj (op W) from 1))) ∧
        Function.Bijective (fun r : I →₀ globalFunctions V.V.obj =>
          r.sum fun i a => globalFunctionsMap s.1.hom a * b i)

/-- Given such a chart, every section over `V` of the direct image of `L M` is a unique finite sum
of values of the maps adjoint to multiplication by the `τ i`. -/
private theorem HasBasisChart.bijective {X Y : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom Y X} {hX : IsDeligneMumford X} {hY : IsDeligneMumford Y}
    {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} {I : Type (u + 1)}
    {τ : I → (𝟙_ (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))) ⟶
      𝟙_ (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))))}
    (h : HasBasisChart f hX hY V τ)
    {L : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) ⥤
      SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))}
    (a : L ⊣ Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hX hY))
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hM : M.IsQuasicoherent) (hV : IsAffineEtaleObject V) :
    Function.Bijective (fun m : I →₀ M.val.obj (op V) => m.sum fun i x =>
      (a.homEquiv M (L.obj M)
        ((λ_ (L.obj M)).inv ≫ (τ i ▷ L.obj M) ≫ (λ_ (L.obj M)).hom)).val.app (op V) x) := by
  obtain ⟨W, hW, s, hs, b, hτ, hb⟩ := h
  exact chart_adjoint_scalar_sum_bijective f hX hY a M hM V hV W hW s hs τ b hτ hb

/-- The Laurent monomials are a basis of the functions on `T ×_S U`, with the map to `A` given up
to equality. -/
private theorem monomial_basis_of_eq {S U : Scheme.{u}} [IsAffine U] (f : U ⟶ S) (r : ℕ)
    {A : AlgSpace.{u}} (e : A ≅ AlgSpace.ofScheme.obj U)
    (q : AlgSpace.ofScheme.obj (pullback (splitTorusOver S (ULift.{u} (Fin r))).X.hom f) ⟶ A)
    (hq : q = AlgSpace.ofScheme.map
      (pullback.snd (splitTorusOver S (ULift.{u} (Fin r))).X.hom f) ≫ e.inv)
    (b : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) → globalFunctions
      (AlgSpace.ofScheme.obj (pullback (splitTorusOver S (ULift.{u} (Fin r))).X.hom f)).obj)
    (t : pullback (splitTorusOver S (ULift.{u} (Fin r))).X.hom f ⟶
      (splitTorusOver S (ULift.{u} (Fin r))).X.left)
    (ht : t = 𝟙 _ ≫ pullback.fst (splitTorusOver S (ULift.{u} (Fin r))).X.hom f)
    (hb : ∀ i, (b i).val ((yoneda.obj
        (pullback (splitTorusOver S (ULift.{u} (Fin r))).X.hom f)).elementsMk
          (op (pullback (splitTorusOver S (ULift.{u} (Fin r))).X.hom f)) (𝟙 _)) =
      (Scheme.Γ.map t.op) (splitTorusMonomial S (fun j : Fin r => i.down.toAdd j))) :
    Function.Bijective (fun c : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) →₀
        globalFunctions A.obj => c.sum fun i a => globalFunctionsMap q.hom a * b i) := by
  subst hq
  rw [Category.id_comp] at ht
  subst ht
  exact splitTorusMonomial_chart_basis f r e b hb

/-- The Laurent monomials form a basis on the product of the torus with an affine étale chart. -/
private theorem splitTorus_hasBasisChart {S : Scheme.{u}} (r : ℕ)
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (hP : IsDeligneMumford (groupSchemeActionProduct
      (splitTorusOver S (ULift.{u} (Fin r))).X Y).X)
    (V : AlgebraicSpaceEtaleObject Y.X.toSchPseudofunctor) (hV : IsAffineEtaleObject V) :
    HasBasisChart (groupSchemeActionProjectionPseudofunctor
        (splitTorusOver S (ULift.{u} (Fin r))).X Y) hY hP V
      (fun i : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
        splitTorusMonomialMultiplication Y i.down) := by
  obtain ⟨U, hU, ⟨eV⟩⟩ := id hV
  obtain ⟨f, w, hw, s, hs, hfst, hcart⟩ :=
    exists_groupProduct_chart (splitTorusOver S (ULift.{u} (Fin r))).X Y hY hP V eV
  have hZ : IsAffine (pullback (splitTorusOver S (ULift.{u} (Fin r))).X.hom f) :=
    isAffine_of_isAffineHom (pullback.snd (splitTorusOver S (ULift.{u} (Fin r))).X.hom f)
  choose b hb hτ using fun i : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
    exists_monomial_chart_function Y i.down
      ⟨AlgSpace.ofScheme.obj (pullback (splitTorusOver S (ULift.{u} (Fin r))).X.hom f), w, hw⟩
  exact ⟨⟨_, w, hw⟩, ⟨_, hZ, ⟨Iso.refl _⟩⟩, s, hcart, b, hτ,
    monomial_basis_of_eq f r eV s.1 hs b _
      (hfst (op (pullback (splitTorusOver S (ULift.{u} (Fin r))).X.hom f)) (𝟙 _))
      fun i => hb i _⟩

/-- Let `T` be the split torus of rank `r` over `S`, `Y` a Deligne-Mumford stack over `S`,
`p : T × Y ⟶ Y` the projection, `L` a left adjoint of the direct image of modules along `p` and
`H` a quasi-coherent module on `Y`. Over an affine étale chart `V` of `Y`, every section of the
direct image of `L H` is a unique finite sum, over the Laurent monomials, of values at sections of
`H` over `V` of the maps adjoint to multiplication by the monomial. -/
@[blueprint "split_torus_chart_monomial_sums"]
theorem splitTorus_chart_monomial_sum_bijective {S : Scheme.{u}} (r : ℕ)
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (hP : IsDeligneMumford (groupSchemeActionProduct
      (splitTorusOver S (ULift.{u} (Fin r))).X Y).X)
    {L : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)) ⥤
      SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (groupSchemeActionProduct
        (splitTorusOver S (ULift.{u} (Fin r))).X Y).X.toSchPseudofunctor))}
    (a : L ⊣ Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism
      (groupSchemeActionProjectionPseudofunctor
        (splitTorusOver S (ULift.{u} (Fin r))).X Y) hY hP))
    (H : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)))
    (hH : H.IsQuasicoherent)
    (V : AlgebraicSpaceEtaleObject Y.X.toSchPseudofunctor) (hV : IsAffineEtaleObject V) :
    Function.Bijective
      (fun m : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) →₀ H.val.obj (op V) =>
        m.sum fun i x => (a.homEquiv H (L.obj H)
          ((λ_ (L.obj H)).inv ≫ (splitTorusMonomialMultiplication Y i.down ▷ L.obj H) ≫
            (λ_ (L.obj H)).hom)).val.app (op V) x) :=
  (splitTorus_hasBasisChart r Y hY hP V hV).bijective a H hH hV

end HodgeAtoms
