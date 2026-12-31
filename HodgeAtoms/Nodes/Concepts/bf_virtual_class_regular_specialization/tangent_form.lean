module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.graded_cotangent
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionCriteria.AffineExistence
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Realize a form on global sections by a section of the pulled-back dual. -/
theorem regularSpecialization_tangentForm {Z Y : Scheme.{0}} [IsAffine Z]
    (p : Y ⟶ Z) (M : Z.Modules) [M.IsQuasicoherent]
    (t : Γ(M, ⊤) →ₛₗ[p.appTop.hom] Γ(Y, ⊤)) :
    ∃ v : (Scheme.Modules.pullback p).obj M ⟶ 𝟙_ Y.Modules, ∀ x : Γ(M, ⊤),
      (show Γ(Y, ⊤) from v.app ⊤ (p.pullbackSections M ⊤ x)) = t x := by
  let N := (Scheme.Modules.pushforward p).obj (𝟙_ Y.Modules)
  let G : Z.Modules ⥤ ModuleCat Γ(Z, ⊤) := SheafOfModules.evaluation Z.ringCatSheaf (op ⊤)
  let adj := Stacks.Coherent.affineTildeAdjunction Z
  have : IsIso (adj.counit.app M) := Stacks.Coherent.isIso_affineTildeAdjunction_counit_app Z M
  let u : G.obj M ⟶ G.obj N := ConcreteCategory.ofHom
    { toFun := fun x => t x
      map_add' := fun x y => t.map_add x y
      map_smul' := fun r x => t.map_smulₛₗ r x }
  let w : M ⟶ N := inv (adj.counit.app M) ≫ (adj.homEquiv _ _).symm u
  have hw : G.map w = u := by
    have h : adj.counit.app M ≫ w = (adj.homEquiv _ _).symm u := by
      unfold w
      rw [IsIso.hom_inv_id_assoc]
    have e := congrArg (adj.homEquiv _ _) h
    have hc : adj.homEquiv _ M (adj.counit.app M) = 𝟙 _ :=
      by rw [← adj.homEquiv_symm_id, Equiv.apply_symm_apply]
    rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply] at e
    change adj.homEquiv _ M (adj.counit.app M) ≫ G.map w = u at e
    rw [hc, Category.id_comp] at e
    exact e
  let a := Scheme.Modules.pullbackPushforwardAdjunction p
  refine ⟨(a.homEquiv M (𝟙_ Y.Modules)).symm w, fun x => ?_⟩
  refine (Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply p
    ((a.homEquiv M (𝟙_ Y.Modules)).symm w) ⊤ x).symm.trans ?_
  change ((a.homEquiv M (𝟙_ Y.Modules)) ((a.homEquiv M (𝟙_ Y.Modules)).symm w)).app ⊤ x = _
  rw [Equiv.apply_symm_apply]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hw) x

/-- Graded algebra points are stable under all linear forms on the
chart differential module, evaluated on the conormal differential. -/
theorem regularSpecialization_stableCoordinates
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (c : RelativeConeEmbeddingChart p) [IsClosedImmersion c.i] [IsAffine c.U]
    (hI : (c.i.conormal.obj).IsQuasicoherent) (V : QuasicoherentSheaf c.U)
    (d : c.i.conormal.obj ⟶ V.obj) (hd : IsChartCotangentDifferential hS a c V.obj d)
    (T : Over c.U)
    {P : Type} [CommRing P] (I : Ideal P) [Algebra (P ⧸ I) Γ(T.left, ⊤)]
    (e : I.Cotangent → Γ(c.i.conormal.obj, ⊤))
    (H : ∀ m : I.Cotangent → Γ(T.left, ⊤),
      (∃ z : T ⟶ Over.mk c.i.normalConeToBase, ∀ x, normalConeSectionValue c.i T z (e x) = m x) ↔
      ∃ ρ : I.AssociatedGraded →ₐ[P ⧸ I] Γ(T.left, ⊤),
        ∀ x, ρ (Ideal.AssociatedGraded.ofCotangent I x) = m x)
    (ρ : I.AssociatedGraded →ₐ[P ⧸ I] Γ(T.left, ⊤))
    :
    let M : c.U.Modules := V.obj
    ∀ t : Γ(M, ⊤) →ₛₗ[T.hom.appTop.hom] Γ(T.left, ⊤),
    ∃ ρ' : I.AssociatedGraded →ₐ[P ⧸ I] Γ(T.left, ⊤), ∀ x,
      ρ' (Ideal.AssociatedGraded.ofCotangent I x) =
        ρ (Ideal.AssociatedGraded.ofCotangent I x) + t (Scheme.Modules.Hom.app d ⊤ (e x)) := by
  intro M t
  obtain ⟨v, hv⟩ := regularSpecialization_tangentForm T.hom M t
  obtain ⟨ρ', hρ'⟩ := regularSpecialization_gradedTranslation hS a c hI V d hd T v I e H ρ
  refine ⟨ρ', fun x => (hρ' x).trans (congrArg (_ + ·) ?_)⟩
  refine Eq.trans ?_ (hv (Scheme.Modules.Hom.app d ⊤ (e x)))
  exact congrArg (v.app ⊤) (T.hom.pullbackSections_naturality c.i.conormal.obj ⊤ d (e x))

end HodgeAtoms.Stack
