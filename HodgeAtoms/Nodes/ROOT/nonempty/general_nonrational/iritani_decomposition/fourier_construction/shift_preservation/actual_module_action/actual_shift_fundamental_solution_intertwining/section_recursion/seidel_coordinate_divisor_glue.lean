module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Gluing
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.seidel_coordinate_divisor_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_of_map_to_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_of_map_to_line.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serretwist.api
import StacksFrontier.AlgebraicGeometry.ModuleLimits.MapDescentGlue

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Restricting a rescaled global section to an open subscheme rescales the restriction by the
pulled back function. -/
theorem sdcd_restrictSection_smul {A B : Scheme.{0}} (j : A ⟶ B) [IsOpenImmersion j]
    (M : B.Modules) (f : Γ(B, ⊤)) (t : Γ(M, ⊤)) :
    ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app M).app ⊤
        (j.pullbackSectionsLE M ⊤ ⊤ j.preimage_top.ge (f • t)) =
      (Scheme.Hom.appTop j f) • ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app M).app ⊤
        (j.pullbackSectionsLE M ⊤ ⊤ j.preimage_top.ge t) := by
  have happ : Scheme.Hom.appTop j f = j.appLE ⊤ ⊤ j.preimage_top.ge f := by
    change (Scheme.Hom.app j ⊤) f =
      (A.presheaf.map (𝟙 (Opposite.op (⊤ : A.Opens)))) ((Scheme.Hom.app j ⊤) f)
    rw [CategoryTheory.Functor.map_id]
    rfl
  rw [happ]
  exact (congrArg _ (map_smulₛₗ (j.pullbackSectionsLE M ⊤ ⊤ j.preimage_top.ge) f t)).trans
    (Scheme.Modules.Hom.app_smul _ _ _)

/-- Adjunct transition isomorphisms of modules along open immersions are bijective on sections
over opens inside the image. -/
theorem sdcd_bijective_homEquiv_app {X Y : Scheme.{0}} (g : Y ⟶ X) [IsOpenImmersion g]
    (M : X.Modules) {N : Y.Modules} (φ : M.restrict g ⟶ N) [IsIso φ] (W : X.Opens)
    (hW : W ≤ g.opensRange) :
    Function.Bijective (((Scheme.Modules.restrictAdjunction g).homEquiv M N φ).app W) := by
  have hopen : g ''ᵁ (g ⁻¹ᵁ W) = W := by
    apply le_antisymm (Scheme.Hom.image_preimage_le _ _)
    intro x hx
    have hx2 : x ∈ Set.range g := by
      have hx3 := hW hx
      simpa [Scheme.Hom.opensRange] using hx3
    obtain ⟨y, hy⟩ := hx2
    exact ⟨y, by show g y ∈ W; rw [hy]; exact hx, hy⟩
  haveI : IsIso (homOfLE (g.image_preimage_le W)) := by
    rw [show homOfLE (g.image_preimage_le W) = eqToHom hopen from Subsingleton.elim _ _]
    infer_instance
  have h1 : Function.Bijective (M.presheaf.map (homOfLE (g.image_preimage_le W)).op) :=
    ConcreteCategory.bijective_of_isIso _
  have h2 : Function.Bijective (((Scheme.Modules.pushforward g).map φ).app W) :=
    ConcreteCategory.bijective_of_isIso _
  rw [Adjunction.homEquiv_unit]
  exact h2.comp h1

/-- The maps of a span of open immersions are open immersions. -/
theorem sdcd_span_isOpenImmersion {W A₀ A₁ : Scheme.{0}} (j₀ : W ⟶ A₀) (j₁ : W ⟶ A₁)
    [IsOpenImmersion j₀] [IsOpenImmersion j₁] {a b : WalkingSpan} (f : a ⟶ b) :
    IsOpenImmersion ((span j₀ j₁).map f) := by
  cases f with
  | id _ =>
    rw [show (span j₀ j₁).map (WidePushoutShape.Hom.id _) = 𝟙 _ from (span j₀ j₁).map_id _]
    infer_instance
  | init c =>
    cases c
    · show IsOpenImmersion j₀
      infer_instance
    · show IsOpenImmersion j₁
      infer_instance

/-- A span of types whose maps are injective is locally directed. -/
theorem sdcd_isLocallyDirected_span (F : WalkingSpan ⥤ Type)
    (h : ∀ c, Function.Injective (F.map (WidePushoutShape.Hom.init c))) :
    F.IsLocallyDirected := by
  have hmid : ∀ (k : WalkingSpan) (x : F.obj k), F.map (𝟙 k) x = x := by
    intro k x
    rw [CategoryTheory.Functor.map_id]
    rfl
  refine ⟨fun {a b m} fa fb xa xb e => ?_⟩
  cases fa with
  | id _ =>
    cases fb with
    | id _ =>
      have hEq : xa = xb := (hmid _ xa).symm.trans (e.trans (hmid _ xb))
      subst hEq
      exact ⟨_, 𝟙 _, 𝟙 _, xa, hmid _ xa, hmid _ xa⟩
    | init c =>
      exact ⟨WalkingSpan.zero, .init _, 𝟙 WalkingSpan.zero, xb, e.symm.trans (hmid _ xa),
        hmid _ xb⟩
  | init c =>
    cases fb with
    | id _ =>
      exact ⟨WalkingSpan.zero, 𝟙 WalkingSpan.zero, .init _, xa, hmid _ xa, e.trans (hmid _ xb)⟩
    | init c' =>
      have hEq : xa = xb := h c e
      subst hEq
      exact ⟨WalkingSpan.zero, 𝟙 WalkingSpan.zero, 𝟙 WalkingSpan.zero, xa, hmid _ xa,
        hmid _ xa⟩

/-- A span of open immersions of schemes is locally directed. -/
theorem sdcd_span_isLocallyDirected (F : WalkingSpan ⥤ Scheme.{0})
    (hF : ∀ c, IsOpenImmersion (F.map (WidePushoutShape.Hom.init c))) :
    (F ⋙ Scheme.forget).IsLocallyDirected := by
  have h : ∀ c, Function.Injective ((F ⋙ Scheme.forget).map (WidePushoutShape.Hom.init c)) := by
    intro c x y hxy
    have := hF c
    exact (F.map (WidePushoutShape.Hom.init c)).isOpenEmbedding.injective hxy
  exact sdcd_isLocallyDirected_span (F ⋙ Scheme.forget) h

/-- A module on a scheme, restricted along an endomorphism equal to the identity, maps to
itself by the identity on sections. -/
theorem sdcd_adjunct_id_app {X : Scheme.{0}} (g : X ⟶ X) [IsOpenImmersion g] (hg : g = 𝟙 X)
    (M : X.Modules) (V : X.Opens) (e : V = g ⁻¹ᵁ V) (s : Γ(M, V)) :
    M.presheaf.map (eqToHom e).op
      (((Scheme.Modules.restrictAdjunction g).homEquiv M M
        ((Scheme.Modules.restrictFunctorCongr hg).hom.app M ≫
          Scheme.Modules.restrictFunctorId.hom.app M)).app V s) = s := by
  have htapp : ∀ (U : X.Opens) (x : Γ(M, g ''ᵁ U)),
      ((Scheme.Modules.restrictFunctorCongr hg).hom.app M ≫
          Scheme.Modules.restrictFunctorId.hom.app M).app U x =
        M.presheaf.map (eqToHom (show U = 𝟙 X ''ᵁ U by simp)).op
          (M.presheaf.map (eqToHom (show 𝟙 X ''ᵁ U = g ''ᵁ U by simp [hg])).op x) :=
    fun U x => rfl
  have hchain : ∀ (A B C : X.Opens) (u1 : Opposite.op V ⟶ Opposite.op A)
      (u2 : Opposite.op A ⟶ Opposite.op B) (u3 : Opposite.op B ⟶ Opposite.op C)
      (u4 : Opposite.op C ⟶ Opposite.op V),
      M.presheaf.map u4 (M.presheaf.map u3 (M.presheaf.map u2 (M.presheaf.map u1 s))) = s := by
    intro A B C u1 u2 u3 u4
    have h : u1 ≫ u2 ≫ u3 ≫ u4 = 𝟙 _ := Subsingleton.elim _ _
    have h' := congrArg (fun φ => M.presheaf.map φ s) h
    simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
      ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h'
    exact h'
  change M.presheaf.map (eqToHom e).op
    (((Scheme.Modules.restrictFunctorCongr hg).hom.app M ≫
        Scheme.Modules.restrictFunctorId.hom.app M).app (g ⁻¹ᵁ V)
      (M.presheaf.map (homOfLE (g.image_preimage_le V)).op s)) = s
  refine (congrArg (M.presheaf.map (eqToHom e).op) (htapp _ _)).trans ?_
  exact hchain _ _ _ _ _ _ _

/-- Transition maps of equal morphisms agree on sections. -/
theorem sdcd_map_app_congr (F : WalkingSpan ⥤ Scheme.{0}) (G : ∀ k, (F.obj k).Modules)
    (gmap : ∀ (i j : WalkingSpan) (f : i ⟶ j),
      G j ⟶ (Scheme.Modules.pushforward (F.map f)).obj (G i))
    {a b : WalkingSpan} (h h' : a ⟶ b) (hh : h = h') (V : (F.obj b).Opens) (W' : (F.obj a).Opens)
    (e : W' = F.map h ⁻¹ᵁ V) (e' : W' = F.map h' ⁻¹ᵁ V) (s : Γ(G b, V)) :
    (G a).presheaf.map (eqToHom e).op ((gmap _ _ h).app V s) =
      (G a).presheaf.map (eqToHom e').op ((gmap _ _ h').app V s) := by
  subst hh
  rfl

/-- Restricting along an equality of opens and back is the identity. -/
theorem sdcd_presheaf_map_cancel {X : Scheme.{0}} (M : X.Modules) (A B : X.Opens) (h : A = B)
    (x : Γ(M, A)) (u : Opposite.op A ⟶ Opposite.op B) (v : Opposite.op B ⟶ Opposite.op A) :
    M.presheaf.map v (M.presheaf.map u x) = x := by
  subst h
  have h1 : ∀ w : Opposite.op A ⟶ Opposite.op A, M.presheaf.map w = 𝟙 _ := fun w => by
    rw [Subsingleton.elim w (𝟙 _), CategoryTheory.Functor.map_id]
  rw [h1 u, h1 v]
  rfl

/-- Compatibility of transition maps with an identity followed by a map. -/
theorem sdcd_span_map_id_comp (F : WalkingSpan ⥤ Scheme.{0}) (G : ∀ k, (F.obj k).Modules)
    (gmap : ∀ (i j : WalkingSpan) (f : i ⟶ j),
      G j ⟶ (Scheme.Modules.pushforward (F.map f)).obj (G i))
    (hpre : ∀ (k : WalkingSpan) (V : (F.obj k).Opens), F.map (𝟙 k) ⁻¹ᵁ V = V)
    (hid : ∀ (k : WalkingSpan) (V : (F.obj k).Opens) (s : Γ(G k, V)),
      (G k).presheaf.map (eqToHom (hpre k V).symm).op ((gmap _ _ (𝟙 k)).app V s) = s)
    {i k : WalkingSpan} (g : i ⟶ k) (V : (F.obj k).Opens) (s : Γ(G k, V))
    (e : F.map (𝟙 i) ⁻¹ᵁ F.map g ⁻¹ᵁ V = F.map (𝟙 i ≫ g) ⁻¹ᵁ V) :
    (G i).presheaf.map (eqToHom e).op ((gmap _ _ (𝟙 i ≫ g)).app V s) =
      (gmap _ _ (𝟙 i)).app (F.map g ⁻¹ᵁ V) ((gmap _ _ g).app V s) := by
  have e2 : F.map (𝟙 i) ⁻¹ᵁ F.map g ⁻¹ᵁ V = F.map g ⁻¹ᵁ V := hpre i _
  have hy : (gmap _ _ (𝟙 i)).app (F.map g ⁻¹ᵁ V) ((gmap _ _ g).app V s) =
      (G i).presheaf.map (eqToHom e2).op ((gmap _ _ g).app V s) :=
    (sdcd_presheaf_map_cancel (G i) _ _ e2
        ((gmap _ _ (𝟙 i)).app (F.map g ⁻¹ᵁ V) ((gmap _ _ g).app V s))
        (eqToHom e2.symm).op (eqToHom e2).op).symm.trans
      (congrArg ((G i).presheaf.map (eqToHom e2).op) (hid i _ _))
  refine Eq.trans ?_ hy.symm
  exact sdcd_map_app_congr F G gmap _ g (Category.id_comp g) V _ e e2 s

/-- Compatibility of transition maps with a map followed by an identity. -/
theorem sdcd_span_map_comp_id (F : WalkingSpan ⥤ Scheme.{0}) (G : ∀ k, (F.obj k).Modules)
    (gmap : ∀ (i j : WalkingSpan) (f : i ⟶ j),
      G j ⟶ (Scheme.Modules.pushforward (F.map f)).obj (G i))
    (hpre : ∀ (k : WalkingSpan) (V : (F.obj k).Opens), F.map (𝟙 k) ⁻¹ᵁ V = V)
    (hid : ∀ (k : WalkingSpan) (V : (F.obj k).Opens) (s : Γ(G k, V)),
      (G k).presheaf.map (eqToHom (hpre k V).symm).op ((gmap _ _ (𝟙 k)).app V s) = s)
    {i j : WalkingSpan} (f : i ⟶ j) (V : (F.obj j).Opens) (s : Γ(G j, V))
    (e : F.map f ⁻¹ᵁ F.map (𝟙 j) ⁻¹ᵁ V = F.map (f ≫ 𝟙 j) ⁻¹ᵁ V) :
    (G i).presheaf.map (eqToHom e).op ((gmap _ _ (f ≫ 𝟙 j)).app V s) =
      (gmap _ _ f).app (F.map (𝟙 j) ⁻¹ᵁ V) ((gmap _ _ (𝟙 j)).app V s) := by
  have hV : F.map (𝟙 j) ⁻¹ᵁ V = V := hpre j V
  have hy : (gmap _ _ (𝟙 j)).app V s = (G j).presheaf.map (eqToHom hV).op s :=
    (sdcd_presheaf_map_cancel (G j) _ _ hV ((gmap _ _ (𝟙 j)).app V s) (eqToHom hV.symm).op
        (eqToHom hV).op).symm.trans
      (congrArg ((G j).presheaf.map (eqToHom hV).op) (hid j V s))
  refine Eq.trans ?_ (congrArg ((gmap _ _ f).app _) hy).symm
  refine Eq.trans ?_ (NatTrans.naturality_apply (gmap _ _ f).mapPresheaf (eqToHom hV).op s).symm
  exact sdcd_map_app_congr F G gmap _ f (Category.comp_id f) V _ e
    (congrArg (F.map f ⁻¹ᵁ ·) hV) s

/-- For transition maps over a span of schemes, compatibility with composition follows from
compatibility with identities. -/
theorem sdcd_span_map_comp (F : WalkingSpan ⥤ Scheme.{0}) (G : ∀ k, (F.obj k).Modules)
    (gmap : ∀ (i j : WalkingSpan) (f : i ⟶ j),
      G j ⟶ (Scheme.Modules.pushforward (F.map f)).obj (G i))
    (hpre : ∀ (k : WalkingSpan) (V : (F.obj k).Opens), F.map (𝟙 k) ⁻¹ᵁ V = V)
    (hid : ∀ (k : WalkingSpan) (V : (F.obj k).Opens) (s : Γ(G k, V)),
      (G k).presheaf.map (eqToHom (hpre k V).symm).op ((gmap _ _ (𝟙 k)).app V s) = s)
    {i j k : WalkingSpan} (f : i ⟶ j) (g : j ⟶ k) (V : (F.obj k).Opens) (s : Γ(G k, V))
    (e : F.map f ⁻¹ᵁ F.map g ⁻¹ᵁ V = F.map (f ≫ g) ⁻¹ᵁ V) :
    (G i).presheaf.map (eqToHom e).op ((gmap _ _ (f ≫ g)).app V s) =
      (gmap _ _ f).app (F.map g ⁻¹ᵁ V) ((gmap _ _ g).app V s) := by
  cases f with
  | id _ => exact sdcd_span_map_id_comp F G gmap hpre hid g V s e
  | init c =>
    cases g with
    | id _ => exact sdcd_span_map_comp_id F G gmap hpre hid _ V s e

/-- The morphism adjoint to a map out of a restricted module sends a global section to the image of
its restriction. -/
theorem sdcd_homEquiv_app_top {W A : Scheme.{0}} (j : W ⟶ A) [IsOpenImmersion j] (M : A.Modules)
    (N : W.Modules) (φ : M.restrict j ⟶ N) (s : Γ(M, ⊤)) (u : Γ(N, ⊤))
    (h : φ.app ⊤ (M.presheaf.map (homOfLE (le_top : j ''ᵁ ⊤ ≤ ⊤)).op s) = u)
    (e : (⊤ : W.Opens) = j ⁻¹ᵁ ⊤) :
    N.presheaf.map (eqToHom e).op
      (((Scheme.Modules.restrictAdjunction j).homEquiv M N φ).app ⊤ s) = u := by
  rw [Adjunction.homEquiv_unit, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.restrictAdjunction_unit_app_app, ← h]
  refine Eq.trans (NatTrans.naturality_apply φ.mapPresheaf (eqToHom e).op _).symm ?_
  refine congrArg (φ.app ⊤) ?_
  change M.presheaf.map _ (M.presheaf.map _ s) = M.presheaf.map _ s
  rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
  exact congrArg (fun w => M.presheaf.map w s) (Subsingleton.elim _ _)

/-- A morphism from a restriction which is computed by a map into the pushforward takes the
restriction of a global section to the value of that map on it. -/
theorem sdcd_app_image_top {X Y : Scheme.{0}} (g : X ⟶ Y) [IsOpenImmersion g] (M : X.Modules)
    (N : Y.Modules) (φ : N ⟶ (Scheme.Modules.pushforward g).obj M) (ψ : N.restrict g ⟶ M)
    (hψ : ∀ s : Γ(N.restrict g, ⊤), ψ.app ⊤ s =
      M.presheaf.map (eqToHom (g.preimage_image_eq ⊤).symm).op (φ.app (g ''ᵁ ⊤) s))
    (T : Γ(N, ⊤)) (u : Γ(M, ⊤)) (h : φ.app ⊤ T = u) :
    ψ.app ⊤ (N.presheaf.map (homOfLE (le_top : g ''ᵁ ⊤ ≤ ⊤)).op T) = u := by
  subst h
  refine (hψ _).trans ?_
  refine (congrArg (M.presheaf.map _)
    (NatTrans.naturality_apply φ.mapPresheaf (homOfLE (le_top : g ''ᵁ ⊤ ≤ ⊤)).op T)).trans ?_
  exact sdcd_presheaf_map_cancel M (g ⁻¹ᵁ ⊤) (g ⁻¹ᵁ g ''ᵁ ⊤) (g.preimage_image_eq ⊤).symm
    (φ.app ⊤ T) ((TopologicalSpace.Opens.map g.base).map (homOfLE (le_top : g ''ᵁ ⊤ ≤ ⊤))).op
    (eqToHom (g.preimage_image_eq ⊤).symm).op

/-- Global sections of the local modules which are compatible with the transition maps come from
a global section of the glued module. -/
theorem sdcd_exists_glued_section {J : Type} [SmallCategory J] {F : J ⥤ Scheme.{0}}
    (D : TauCeti.ModulesGlueData F) [∀ {i j : J} (f : i ⟶ j), IsOpenImmersion (F.map f)]
    [(F ⋙ Scheme.forget).IsLocallyDirected] [Quiver.IsThin J] (u : ∀ j, Γ(D.obj j, ⊤))
    (h : ∀ {i j : J} (f : i ⟶ j) (e : (⊤ : (F.obj i).Opens) = F.map f ⁻¹ᵁ ⊤),
      (D.obj i).presheaf.map (eqToHom e).op ((D.map f).app ⊤ (u j)) = u i) :
    ∃ s : Γ(D.glued, ⊤), ∀ j, (D.π j).app ⊤ s = u j := by
  let t : ∀ j, Γ((Scheme.Modules.pushforward (colimit.ι F j)).obj (D.obj j), ⊤) := fun j => u j
  have ht : ∀ {i j : J} (f : i ⟶ j), (D.transition f).app ⊤ (t j) = t i := by
    intro i j f
    refine (D.transition_app_apply f ⊤ (t j)).trans ?_
    exact h f _
  obtain ⟨s, hs⟩ := D.exists_π_app (U := ⊤) t ht
  exact ⟨s, fun j => hs j⟩

/-- Modules on the two ends of a span of open immersions with an isomorphism on the apex glue,
and compatible global sections glue. -/
theorem sdcd_exists_span_glue {W A₀ A₁ : Scheme.{0}} (j₀ : W ⟶ A₀) (j₁ : W ⟶ A₁)
    [IsOpenImmersion j₀] [IsOpenImmersion j₁] (M₀ : A₀.Modules) (M₁ : A₁.Modules)
    (α : M₁.restrict j₁ ≅ M₀.restrict j₀) :
    haveI : ∀ {a b : WalkingSpan} (f : a ⟶ b), IsOpenImmersion ((span j₀ j₁).map f) :=
      fun f => sdcd_span_isOpenImmersion j₀ j₁ f
    ∃ (H : (colimit (span j₀ j₁)).Modules)
      (e₀ : H.restrict (colimit.ι (span j₀ j₁) WalkingSpan.left) ≅ M₀)
      (e₁ : H.restrict (colimit.ι (span j₀ j₁) WalkingSpan.right) ≅ M₁),
      ∀ (s₀ : Γ(M₀, ⊤)) (s₁ : Γ(M₁, ⊤)),
        α.hom.app ⊤ (M₁.presheaf.map (homOfLE (le_top : j₁ ''ᵁ ⊤ ≤ ⊤)).op s₁) =
          M₀.presheaf.map (homOfLE (le_top : j₀ ''ᵁ ⊤ ≤ ⊤)).op s₀ →
        ∃ T : Γ(H, ⊤),
          e₀.hom.app ⊤ (H.presheaf.map (homOfLE (le_top :
              colimit.ι (span j₀ j₁) WalkingSpan.left ''ᵁ ⊤ ≤ ⊤)).op T) = s₀ ∧
          e₁.hom.app ⊤ (H.presheaf.map (homOfLE (le_top :
              colimit.ι (span j₀ j₁) WalkingSpan.right ''ᵁ ⊤ ≤ ⊤)).op T) = s₁ := by
  haveI : ∀ {a b : WalkingSpan} (f : a ⟶ b), IsOpenImmersion ((span j₀ j₁).map f) :=
    fun f => sdcd_span_isOpenImmersion j₀ j₁ f
  haveI := sdcd_span_isLocallyDirected (span j₀ j₁)
    (fun c => sdcd_span_isOpenImmersion j₀ j₁ (WidePushoutShape.Hom.init c))
  haveI : Quiver.IsThin WalkingSpan :=
    fun a b => ⟨fun f g => by cases a <;> cases b <;> cases f <;> cases g <;> rfl⟩
  let F : WalkingSpan ⥤ Scheme.{0} := span j₀ j₁
  let G : ∀ k : WalkingSpan, (F.obj k).Modules := fun k => match k with
    | none => (M₀.restrict j₀ : W.Modules)
    | some .left => M₀
    | some .right => M₁
  let t : ∀ {i j : WalkingSpan} (f : i ⟶ j),
      (Scheme.Modules.restrictFunctor (F.map f)).obj (G j) ⟶ G i := fun {i j} f =>
    match i, j, f with
    | _, _, .init .right => α.hom
    | _, _, .init .left => 𝟙 _
    | _, _, .id k =>
        (Scheme.Modules.restrictFunctorCongr (F.map_id k)).hom.app (G k) ≫
          Scheme.Modules.restrictFunctorId.hom.app (G k)
  let gmap : ∀ {i j : WalkingSpan} (f : i ⟶ j),
      G j ⟶ (Scheme.Modules.pushforward (F.map f)).obj (G i) := fun f =>
    (Scheme.Modules.restrictAdjunction (F.map f)).homEquiv _ _ (t f)
  have hpre : ∀ (k : WalkingSpan) (V : (F.obj k).Opens), F.map (𝟙 k) ⁻¹ᵁ V = V := fun k V =>
    (congrArg (fun φ : F.obj k ⟶ F.obj k => φ ⁻¹ᵁ V) (F.map_id k)).trans rfl
  have hid : ∀ (k : WalkingSpan) (V : (F.obj k).Opens) (s : Γ(G k, V)),
      (G k).presheaf.map (eqToHom (hpre k V).symm).op ((gmap (𝟙 k)).app V s) = s := by
    intro k V s
    haveI : IsOpenImmersion (F.map (𝟙 k)) := sdcd_span_isOpenImmersion j₀ j₁ (𝟙 k)
    exact sdcd_adjunct_id_app (F.map (𝟙 k)) (F.map_id k) (G k) V (hpre k V).symm s
  let D : TauCeti.ModulesGlueData F :=
    { obj := G
      map := gmap
      map_id := hid
      map_comp := fun f g V s =>
        sdcd_span_map_comp F G (fun _ _ f => gmap f) hpre hid f g V s _ }
  have hbij : ∀ {i j : WalkingSpan} (f : i ⟶ j) (V : (F.obj j).Opens),
      V ≤ (F.map f).opensRange → Function.Bijective ((D.map f).app V) := by
    intro i j f V hV
    haveI : IsIso (t f) := by
      cases f with
      | id _ =>
        change IsIso ((Scheme.Modules.restrictFunctorCongr _).hom.app _ ≫
          Scheme.Modules.restrictFunctorId.hom.app _)
        infer_instance
      | init c =>
        cases c
        · change IsIso (𝟙 (M₀.restrict j₀))
          infer_instance
        · change IsIso α.hom
          infer_instance
    haveI : IsOpenImmersion (F.map f) := sdcd_span_isOpenImmersion j₀ j₁ f
    exact sdcd_bijective_homEquiv_app (F.map f) (G j) (t f) V hV
  refine ⟨D.glued, D.restrictGluedIso hbij WalkingSpan.left,
    D.restrictGluedIso hbij WalkingSpan.right, fun s₀ s₁ h => ?_⟩
  let u : ∀ k : WalkingSpan, Γ(D.obj k, ⊤) := fun k => match k with
    | none => M₀.presheaf.map (homOfLE (le_top : j₀ ''ᵁ ⊤ ≤ ⊤)).op s₀
    | some .left => s₀
    | some .right => s₁
  have hu : ∀ {i i' : WalkingSpan} (g : i ⟶ i') (e : (⊤ : (F.obj i).Opens) = F.map g ⁻¹ᵁ ⊤),
      (D.obj i).presheaf.map (eqToHom e).op ((D.map g).app ⊤ (u i')) = u i := by
    intro i i' g e
    cases g with
    | id _ => exact D.map_id i _ _
    | init c =>
      cases c with
      | left => exact sdcd_homEquiv_app_top j₀ M₀ (M₀.restrict j₀) (𝟙 _) s₀ _ rfl _
      | right => exact sdcd_homEquiv_app_top j₁ M₁ (M₀.restrict j₀) α.hom s₁ _ h _
  obtain ⟨s, hs⟩ := sdcd_exists_glued_section D u hu
  refine ⟨s, ?_, ?_⟩
  · rw [TauCeti.ModulesGlueData.restrictGluedIso_hom]
    exact sdcd_app_image_top (colimit.ι F WalkingSpan.left) (D.obj WalkingSpan.left) D.glued
      (D.π WalkingSpan.left) (D.restrictGluedHom WalkingSpan.left)
      (D.restrictGluedHom_app_apply WalkingSpan.left ⊤) s s₀ (hs WalkingSpan.left)
  · rw [TauCeti.ModulesGlueData.restrictGluedIso_hom]
    exact sdcd_app_image_top (colimit.ι F WalkingSpan.right) (D.obj WalkingSpan.right) D.glued
      (D.π WalkingSpan.right) (D.restrictGluedHom WalkingSpan.right)
      (D.restrictGluedHom_app_apply WalkingSpan.right ⊤) s s₁ (hs WalkingSpan.right)

/-- Sections of a module on a scheme glued from two opens pull back to the chart as their
restrictions. -/
theorem sdcd_pullback_chart_section {A B Z : Scheme.{0}} (ι : A ⟶ Z) (g : Z ⟶ B) (κ : A ⟶ B)
    [IsOpenImmersion κ] (h : ι ≫ g = κ) (H : B.Modules) (T : Γ(H, ⊤)) :
    ((Scheme.Modules.restrictFunctorIsoPullback κ).inv.app H).app ⊤
        (((Scheme.Modules.pullbackCongr h).hom.app H).app ⊤
          (((Scheme.Modules.pullbackComp ι g).hom.app H).app ⊤
            (ι.pullbackSectionsLE ((Scheme.Modules.pullback g).obj H) ⊤ ⊤ ι.preimage_top.ge
              (g.pullbackSectionsLE H ⊤ ⊤ g.preimage_top.ge T)))) =
      H.presheaf.map (homOfLE (le_top : κ ''ᵁ ⊤ ≤ ⊤)).op T := by
  have h1 := Scheme.Hom.pullbackSectionsLE_comp_hom g H ⊤ ι ⊤ g.preimage_top.ge
    (W := ⊤) ι.preimage_top.ge T
  have h2 := Scheme.Hom.pullbackSectionsLE_congr (ι ≫ g) H ⊤ ⊤ (by simp) h T
  refine (congrArg (fun x => ((Scheme.Modules.restrictFunctorIsoPullback κ).inv.app H).app ⊤
    (((Scheme.Modules.pullbackCongr h).hom.app H).app ⊤ x)) h1).trans ?_
  refine (congrArg _ h2).trans ?_
  exact (sdcd_restrict_eq κ H T).symm

/-- Line bundles on two opens covering a scheme, with a transition isomorphism matching two
families of sections up to factors, glue to a line bundle whose global sections are given by
compatibly rescaled members of the families. -/
theorem sdcd_exists_glued_bundle {Z : Scheme.{0}} (U : Fin 2 → Z.Opens) (hU : U 0 ⊔ U 1 = ⊤)
    (M : ∀ i, InvertibleSheaf (U i).toScheme) {J : Type} (σ : ∀ i, J → Γ((M i).obj, ⊤))
    (a : J → Γ((U 0 ⊓ U 1).toScheme, ⊤))
    (α : (M 1).obj.restrict (Z.homOfLE (inf_le_right : U 0 ⊓ U 1 ≤ U 1)) ≅
      (M 0).obj.restrict (Z.homOfLE (inf_le_left : U 0 ⊓ U 1 ≤ U 0)))
    (hα : ∀ j, α.hom.app ⊤
        (((Scheme.Modules.restrictFunctorIsoPullback
              (Z.homOfLE (inf_le_right : U 0 ⊓ U 1 ≤ U 1))).inv.app (M 1).obj).app ⊤
          ((Z.homOfLE (inf_le_right : U 0 ⊓ U 1 ≤ U 1)).pullbackSectionsLE (M 1).obj ⊤ ⊤
            (Z.homOfLE (inf_le_right : U 0 ⊓ U 1 ≤ U 1)).preimage_top.ge (σ 1 j))) =
      a j • ((Scheme.Modules.restrictFunctorIsoPullback
              (Z.homOfLE (inf_le_left : U 0 ⊓ U 1 ≤ U 0))).inv.app (M 0).obj).app ⊤
          ((Z.homOfLE (inf_le_left : U 0 ⊓ U 1 ≤ U 0)).pullbackSectionsLE (M 0).obj ⊤ ⊤
            (Z.homOfLE (inf_le_left : U 0 ⊓ U 1 ≤ U 0)).preimage_top.ge (σ 0 j))) :
    ∃ (L : InvertibleSheaf Z) (e : ∀ i, (Scheme.Modules.pullback (U i).ι).obj L.obj ≅ (M i).obj),
      ∀ (j : J) (f : ∀ i, Γ((U i).toScheme, ⊤)),
        Scheme.Hom.appTop (Z.homOfLE (inf_le_right : U 0 ⊓ U 1 ≤ U 1)) (f 1) * a j =
          Scheme.Hom.appTop (Z.homOfLE (inf_le_left : U 0 ⊓ U 1 ≤ U 0)) (f 0) →
        ∃ T : Γ(L.obj, ⊤), ∀ i,
          (U i).ι.pullbackSectionsLE L.obj ⊤ ⊤ (U i).ι.preimage_top.ge T =
            (e i).inv.app ⊤ (f i • σ i j) := by
  let j0 : (U 0 ⊓ U 1).toScheme ⟶ (U 0).toScheme :=
    Z.homOfLE (inf_le_left : U 0 ⊓ U 1 ≤ U 0)
  let j1 : (U 0 ⊓ U 1).toScheme ⟶ (U 1).toScheme :=
    Z.homOfLE (inf_le_right : U 0 ⊓ U 1 ≤ U 1)
  haveI : IsOpenImmersion j0 := by
    dsimp only [j0]
    infer_instance
  haveI : IsOpenImmersion j1 := by
    dsimp only [j1]
    infer_instance
  haveI : ∀ {a b : WalkingSpan} (f : a ⟶ b), IsOpenImmersion ((span j0 j1).map f) :=
    fun f => sdcd_span_isOpenImmersion j0 j1 f
  obtain ⟨H, e0, e1, hglue⟩ := sdcd_exists_span_glue j0 j1 (M 0).obj (M 1).obj α
  obtain ⟨eGlue, he0, he1, -⟩ := sdcd_colimit_span_opens_iso (U 0) (U 1) hU
  let Lmod : Z.Modules := (Scheme.Modules.pullback eGlue.inv).obj H
  have hιeq0 : (U 0).ι ≫ eGlue.inv = colimit.ι (span j0 j1) WalkingSpan.left := by
    rw [← he0]
    exact (Category.assoc _ _ _).trans ((congrArg _ eGlue.hom_inv_id).trans (Category.comp_id _))
  have hιeq1 : (U 1).ι ≫ eGlue.inv = colimit.ι (span j0 j1) WalkingSpan.right := by
    rw [← he1]
    exact (Category.assoc _ _ _).trans ((congrArg _ eGlue.hom_inv_id).trans (Category.comp_id _))
  let isoM0 : (Scheme.Modules.pullback (U 0).ι).obj Lmod ≅ (M 0).obj :=
    (Scheme.Modules.pullbackComp (U 0).ι eGlue.inv).app H ≪≫
      (Scheme.Modules.pullbackCongr hιeq0).app H ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback
        (colimit.ι (span j0 j1) WalkingSpan.left)).app H).symm ≪≫ e0
  let isoM1 : (Scheme.Modules.pullback (U 1).ι).obj Lmod ≅ (M 1).obj :=
    (Scheme.Modules.pullbackComp (U 1).ι eGlue.inv).app H ≪≫
      (Scheme.Modules.pullbackCongr hιeq1).app H ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback
        (colimit.ι (span j0 j1) WalkingSpan.right)).app H).symm ≪≫ e1
  let isoM : ∀ i : Fin 2, (Scheme.Modules.pullback (U i).ι).obj Lmod ≅ (M i).obj :=
    fun i => match i with
      | 0 => isoM0
      | 1 => isoM1
  have hLinv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Z Lmod :=
    sdcd_isInvertible_of_two_opens U hU Lmod M isoM
  refine ⟨⟨Lmod, hLinv⟩, isoM, fun j f hf => ?_⟩
  have hcompat : α.hom.app ⊤
        ((M 1).obj.presheaf.map (homOfLE (le_top : j1 ''ᵁ ⊤ ≤ ⊤)).op (f 1 • σ 1 j)) =
      (M 0).obj.presheaf.map (homOfLE (le_top : j0 ''ᵁ ⊤ ≤ ⊤)).op (f 0 • σ 0 j) := by
    refine (congrArg _ ((sdcd_restrict_eq j1 (M 1).obj (f 1 • σ 1 j)).trans
      (sdcd_restrictSection_smul j1 (M 1).obj (f 1) (σ 1 j)))).trans (Eq.trans ?_
      ((sdcd_restrict_eq j0 (M 0).obj (f 0 • σ 0 j)).trans
        (sdcd_restrictSection_smul j0 (M 0).obj (f 0) (σ 0 j))).symm)
    refine (Scheme.Modules.Hom.app_smul α.hom _ _).trans ?_
    refine (congrArg _ (hα j)).trans ?_
    exact (smul_smul _ _ _).trans (congrArg (· • _) hf)
  obtain ⟨TH, h0, h1⟩ := hglue (f 0 • σ 0 j) (f 1 • σ 1 j) hcompat
  refine ⟨eGlue.inv.pullbackSectionsLE H ⊤ ⊤ eGlue.inv.preimage_top.ge TH, fun i => ?_⟩
  have key : ∀ (i : Fin 2) (s : Γ((M i).obj, ⊤))
      (x : Γ((Scheme.Modules.pullback (U i).ι).obj Lmod, ⊤)),
      (isoM i).hom.app ⊤ x = s → x = (isoM i).inv.app ⊤ s := by
    intro i s x hx
    rw [← hx]
    exact (ConcreteCategory.congr_hom (congrArg (fun φ => φ.app ⊤) (isoM i).hom_inv_id) x).symm
  apply key
  fin_cases i
  · exact (congrArg (e0.hom.app ⊤) (sdcd_pullback_chart_section (U 0).ι eGlue.inv
      (colimit.ι (span j0 j1) WalkingSpan.left) hιeq0 H TH)).trans h0
  · exact (congrArg (e1.hom.app ⊤) (sdcd_pullback_chart_section (U 1).ι eGlue.inv
      (colimit.ι (span j0 j1) WalkingSpan.right) hιeq1 H TH)).trans h1

/-- A section restricting on an open to a section of the glued chart has the same
nonvanishing locus there. -/
theorem sdcd_preimage_nonvanishingLocus {Z : Scheme.{0}} (U : Z.Opens) (L : InvertibleSheaf Z)
    (M : InvertibleSheaf U.toScheme) (e : (Scheme.Modules.pullback U.ι).obj L.obj ≅ M.obj)
    (T : Γ(L.obj, ⊤)) (t : Γ(M.obj, ⊤))
    (h : U.ι.pullbackSectionsLE L.obj ⊤ ⊤ U.ι.preimage_top.ge T = e.inv.app ⊤ t) :
    U.ι ⁻¹ᵁ L.obj.nonvanishingLocus T = M.obj.nonvanishingLocus t := by
  have h1 := Scheme.Modules.nonvanishingLocus_hom_app e.symm t
  rw [Iso.symm_hom, ← h] at h1
  have h2 := Scheme.Hom.nonvanishingLocus_pullbackSectionsLE U.ι (M := L.obj)
    (U := ⊤) (V := ⊤) U.ι.preimage_top.ge T
  rw [top_inf_eq] at h2
  exact h2.symm.trans h1

/-- A nonvanishing section over an open subscheme gives a nonvanishing local section. -/
theorem sdcd_exists_local_section {Z : Scheme.{0}} (U : Z.Opens) (L : InvertibleSheaf Z)
    (M : InvertibleSheaf U.toScheme) (e : (Scheme.Modules.pullback U.ι).obj L.obj ≅ M.obj)
    (t : Γ(M.obj, ⊤)) (z : U.toScheme) (hz : z ∈ M.obj.nonvanishingLocus t) :
    ∃ a : Γ(L.obj, U), U.ι z ∈ L.obj.nonvanishingLocus a := by
  let x : Γ((Scheme.Modules.pullback U.ι).obj L.obj, ⊤) := e.inv.app ⊤ t
  let a0 : Γ(L.obj, U.ι ''ᵁ ⊤) :=
    ((Scheme.Modules.restrictFunctorIsoPullback U.ι).inv.app L.obj).app ⊤ x
  have h1 : U.ι.pullbackSectionsLE L.obj (U.ι ''ᵁ ⊤) ⊤ (U.ι.preimage_image_eq ⊤).ge a0 = x := by
    have h := Scheme.Modules.restrictFunctorIsoPullback_hom_app_restrictAppIso_inv L.obj U.ι ⊤ a0
    rw [Stacks.AlgebraicGeometry.ModuleLimits.restrictAppIso_eq_refl] at h
    refine h.symm.trans ?_
    exact ConcreteCategory.congr_hom (congrArg (fun φ => φ.app ⊤)
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app L.obj).inv_hom_id) x
  have h2 := Scheme.Hom.nonvanishingLocus_pullbackSectionsLE U.ι (M := L.obj)
    (U := U.ι ''ᵁ ⊤) (V := ⊤) (U.ι.preimage_image_eq ⊤).ge a0
  rw [h1] at h2
  have h3 : ((Scheme.Modules.pullback U.ι).obj L.obj).nonvanishingLocus x =
      M.obj.nonvanishingLocus t :=
    Scheme.Modules.nonvanishingLocus_hom_app e.symm t
  have h4 : z ∈ ⊤ ⊓ U.ι ⁻¹ᵁ L.obj.nonvanishingLocus a0 := by
    rw [← h2, h3]
    exact hz
  refine ⟨L.obj.presheaf.map (eqToHom U.ι_image_top.symm).op a0, ?_⟩
  rw [Scheme.Modules.nonvanishingLocus_map]
  exact ⟨z.2, h4.2⟩

/-- Two global sections whose chart expressions differ by a function differ by that function on
the chart. -/
theorem sdcd_res_eq_smul_res {Z : Scheme.{0}} (U : Z.Opens) (L : Z.Modules)
    (M : U.toScheme.Modules) (e : (Scheme.Modules.pullback U.ι).obj L ≅ M)
    (T T' : Γ(L, ⊤)) (t : Γ(M, ⊤)) (r : Γ(U.toScheme, ⊤)) (r' : Γ(Z, U))
    (hs : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U) (hr : U.ι.appLE U ⊤ hs r' = r)
    (h : U.ι.pullbackSectionsLE L ⊤ ⊤ U.ι.preimage_top.ge T = e.inv.app ⊤ t)
    (h' : U.ι.pullbackSectionsLE L ⊤ ⊤ U.ι.preimage_top.ge T' = e.inv.app ⊤ (r • t)) :
    L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op T' =
      r' • L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op T := by
  apply sdcd_pullbackSections_opens_injective U L hs
  have hres : ∀ X : Γ(L, ⊤), U.ι.pullbackSectionsLE L U ⊤ hs
        (L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op X) =
      U.ι.pullbackSectionsLE L ⊤ ⊤ U.ι.preimage_top.ge X := fun X =>
    Scheme.Hom.pullbackSectionsLE_map U.ι L ⊤ ⊤ U.ι.preimage_top.ge (homOfLE le_top) hs X
  refine (hres T').trans (h'.trans ?_)
  refine Eq.symm ((map_smulₛₗ (U.ι.pullbackSectionsLE L U ⊤ hs) _ _).trans ?_)
  refine (congrArg₂ (· • ·) hr ((hres T).trans h)).trans ?_
  exact (Scheme.Modules.Hom.app_smul e.inv _ _).symm

/-- A line bundle with a global section not vanishing along a curve has degree zero on it. -/
theorem sdcd_eulerDegree_pullback_eq_zero {Z : Scheme.{0}}
    (c : ProjectiveSpace (Fin 2) S ⟶ Z) (L : InvertibleSheaf Z) (T : Γ(L.obj, ⊤))
    (h : ⊤ ≤ c ⁻¹ᵁ L.obj.nonvanishingLocus T) :
    letI : (ProjectiveSpace (Fin 2) S).Over S := ⟨ProjectiveSpace.toBase (Fin 2) S⟩
    InvertibleSheaf.eulerDegree ℂ ((InvertibleSheaf.pullback c).obj L) = 0 := by
  letI : (ProjectiveSpace (Fin 2) S).Over S := ⟨ProjectiveSpace.toBase (Fin 2) S⟩
  haveI : IsProper (ProjectiveSpace (Fin 2) S ↘ S) := ProjectiveSpace.toBaseProper _ _
  let N : InvertibleSheaf (ProjectiveSpace (Fin 2) S) := (InvertibleSheaf.pullback c).obj L
  let cT : Γ(N.obj, ⊤) := c.pullbackSectionsLE L.obj ⊤ ⊤ c.preimage_top.ge T
  have htop : ⊤ ≤ N.obj.nonvanishingLocus cT := by
    have e : N.obj.nonvanishingLocus cT = c ⁻¹ᵁ L.obj.nonvanishingLocus T := by
      refine (Scheme.Hom.nonvanishingLocus_pullbackSectionsLE c (M := L.obj)
        c.preimage_top.ge T).trans ?_
      rw [top_inf_eq]
    rw [e]
    exact h
  rw [← LineBundleClass.eulerDegree_mk,
    LineBundleClass.mk_eq_one_of_top_le_nonvanishingLocus (L := N) cT htop]
  exact LineBundleClass.eulerDegree_one ..

/-- A line bundle with two global sections related by the coordinate ratios of a map to the
projective line, each not vanishing along its chart of a curve which the map splits, has degree
one on the curve. -/
theorem sdcd_eulerDegree_pullback_eq_one {Z : Scheme.{0}}
    (G : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ))
    (c : ProjectiveSpace (Fin 2) S ⟶ Z) (hGc : c ≫ G = (standardProjectiveComparison 1).inv)
    (L : InvertibleSheaf Z) (T : Fin 2 → Γ(L.obj, ⊤))
    (hrel : ∀ i j : Fin 2, i ≠ j →
      L.obj.presheaf.map (homOfLE (le_top : G ⁻¹ᵁ Proj.basicOpen
          (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.X i) ≤ ⊤)).op (T j) =
        G.appLE (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.X i))
          _ le_rfl (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)
            (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i j)) •
        L.obj.presheaf.map (homOfLE (le_top : G ⁻¹ᵁ Proj.basicOpen
          (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.X i) ≤ ⊤)).op (T i))
    (hnv : ∀ i : Fin 2, (standardProjectiveComparison 1).inv ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.X i) ≤
      c ⁻¹ᵁ L.obj.nonvanishingLocus (T i)) :
    letI : (ProjectiveSpace (Fin 2) S).Over S := ⟨ProjectiveSpace.toBase (Fin 2) S⟩
    InvertibleSheaf.eulerDegree ℂ ((InvertibleSheaf.pullback c).obj L) = 1 := by
  letI : (ProjectiveSpace (Fin 2) S).Over S := ⟨ProjectiveSpace.toBase (Fin 2) S⟩
  haveI : IsProper (ProjectiveSpace (Fin 2) S ↘ S) := ProjectiveSpace.toBaseProper _ _
  let P1 : Scheme.{0} := ProjectiveSpace (Fin 2) S
  let G1 : P1 ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) :=
    (standardProjectiveComparison 1).inv
  let D : Fin 2 → (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)).Opens := fun i =>
    Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.X i)
  let N : InvertibleSheaf P1 := (InvertibleSheaf.pullback c).obj L
  let V : Fin 2 → P1.Opens := fun i => G1 ⁻¹ᵁ D i
  let sN : Fin 2 → Γ(N.obj, ⊤) := fun i =>
    c.pullbackSectionsLE L.obj ⊤ ⊤ c.preimage_top.ge (T i)
  have hVc : ∀ i, V i ≤ c ⁻¹ᵁ (G ⁻¹ᵁ D i) := by
    intro i
    rw [← Scheme.Hom.comp_preimage, hGc]
  have hcres : ∀ (i j : Fin 2),
      N.obj.presheaf.map (V i).leTop.op (sN j) =
        c.pullbackSectionsLE L.obj (G ⁻¹ᵁ D i) (V i) (hVc i)
          (L.obj.presheaf.map (homOfLE (le_top : G ⁻¹ᵁ D i ≤ ⊤)).op (T j)) := by
    intro i j
    exact (Scheme.Hom.presheaf_map_pullbackSectionsLE c L.obj ⊤ ⊤
        c.preimage_top.ge (V i).leTop (T j)).trans
      (Scheme.Hom.pullbackSectionsLE_map c L.obj ⊤ (V i) le_top
        (homOfLE le_top) (hVc i) (T j)).symm
  have hrel' : ∀ (i j : Fin 2),
      G1.appLE (D i) (V i) le_rfl (Proj.awayToSection
          (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.X i)
          (TauCeti.MvPolynomial.awayXRatio i j)) •
        N.obj.presheaf.map (V i).leTop.op (sN i) =
      N.obj.presheaf.map (V i).leTop.op (sN j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [TauCeti.MvPolynomial.awayXRatio_self, map_one, map_one, one_smul]
    have hr : c.appLE (G ⁻¹ᵁ D i) (V i) (hVc i) (G.appLE (D i) (G ⁻¹ᵁ D i) le_rfl
          (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.X i)
            (TauCeti.MvPolynomial.awayXRatio i j))) =
        G1.appLE (D i) (V i) le_rfl (Proj.awayToSection
          (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.X i)
          (TauCeti.MvPolynomial.awayXRatio i j)) :=
      sdcd_appLE_appLE_of_comp c G G1 hGc (D i) (G ⁻¹ᵁ D i) (V i) le_rfl (hVc i) le_rfl _
    rw [hcres, hcres, hrel i j hij, ← hr]
    exact (map_smulₛₗ (c.pullbackSectionsLE L.obj (G ⁻¹ᵁ D i) (V i) (hVc i)) _ _).symm
  let cP : ℂ →+* Γ(P1, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
      (ProjectiveSpace.toBase (Fin 2) S).appTop).hom
  have hcP : P1.toSpecΓ ≫ Spec.map (CommRingCat.ofHom cP) =
      ProjectiveSpace.toBase (Fin 2) S := by
    show P1.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
        (ProjectiveSpace.toBase (Fin 2) S).appTop).hom)) = _
    simp [P1, ← Scheme.toSpecΓ_naturality_assoc]
  have hcomp1 : (standardProjectiveComparison 1).hom ≫
        ProjectiveSpace.toBase (Fin 2) S = Proj.projToSpec (Fin 2) ℂ := by
    show (standardProjectiveComparison 1).hom ≫
        ProjectiveSpace.toBase (Fin 2) (Spec ↧ℂ) = Proj.projToSpec (Fin 2) ℂ
    unfold standardProjectiveComparison ProjectiveSpace.toBase
    exact IsPullback.isoPullback_hom_fst _
  have hGP : G1 ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) =
      P1.toSpecΓ ≫ Spec.map (CommRingCat.ofHom cP) := by
    refine Eq.trans ?_ hcP.symm
    rw [Proj.toSpecCoeff_def]
    have h : (standardProjectiveComparison 1).inv ≫ Proj.projToSpec (Fin 2) ℂ =
        ProjectiveSpace.toBase (Fin 2) S := (Iso.inv_comp_eq _).mpr hcomp1.symm
    exact h
  have hcover : ⨆ i, V i = ⊤ := by
    have e : ∀ i, V i = G1 ⁻¹ᵁ D i := fun _ => rfl
    rw [iSup_congr e, ← Scheme.Hom.preimage_iSup,
      show ⨆ i, D i = ⊤ from Proj.iSup_basicOpen_X_eq_top .., Scheme.Hom.preimage_top]
  have hmem : ∀ i, V i ≤ N.obj.nonvanishingLocus (sN i) := by
    intro i
    have e : N.obj.nonvanishingLocus (sN i) = c ⁻¹ᵁ L.obj.nonvanishingLocus (T i) := by
      refine (Scheme.Hom.nonvanishingLocus_pullbackSectionsLE c (M := L.obj)
        c.preimage_top.ge (T i)).trans ?_
      rw [top_inf_eq]
    rw [e]
    exact hnv i
  obtain ⟨e⟩ := sdcd_nonempty_iso_twisting G1 cP hGP N sN V (fun _ => rfl) hcover hmem hrel'
  have e' : N.obj ≅ projectiveLineO1.obj := by
    rw [projectiveLineO1_eq_pullback, projectiveLineSerreTwist_one_eq_standardProjectiveO1_two]
    exact e.symm
  exact (InvertibleSheaf.eulerDegree_congr (k := ℂ) (L := N) (M := projectiveLineO1) e').trans
    projectiveLineO1_eulerDegree

end HodgeAtoms
