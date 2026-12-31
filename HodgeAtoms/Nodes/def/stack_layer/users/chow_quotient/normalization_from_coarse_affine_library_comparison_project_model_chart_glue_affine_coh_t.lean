module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import StacksFrontier.AlgebraicGeometry.Stacks.NormalizationBaseChange
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.map_comp_iso_assoc
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.cover_amalgamation
import StacksFrontier.AlgebraicGeometry.Gluing.AffineCompatible
import StacksFrontier.AlgebraicGeometry.Limits.ContainingRangeAtStep
public import StacksFrontier.CategoryTheory.Sites.Descent.StrongTransDescentData

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack



universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Decomposition step of the atlas-lifted essential surjectivity gluing lemma: transport of
isomorphisms along morphisms (defined from `C`) is coherent under composition. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart.glue_affine_coh_t"]
theorem normalization_from_coarse_affine_library_comparison_project_model_chart_glue_affine_coh_t
    (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (U : Scheme.{u})
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans W.W.toStack.toSchPseudofunctor)
    (bU : U ⟶ Spec (CommRingCat.of K))
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (Spec (CommRingCat.of K)))
    (hBU : B.Contains U)
    (hUfin : ∀ V : U.Opens, IsCompact (V : Set U) → (irreducibleComponents V).Finite)
    (S : StackOver (Spec (CommRingCat.of K)))
    (νproj : StackOver.Hom S (W.W.toStackOver X))
    (G : ∀ b : Scheme.{u}ᵒᵖ,
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin))).obj ⟨b⟩ ⥤
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj ⟨b⟩)
    (ξ : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj
      ⟨op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
        (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj⟩)
    (hGobj : ∀ (b : Scheme.{u}ᵒᵖ) (x : b.unop ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin),
      (G b).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨x⟩⟩) =
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p
          (show b.unop ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
            (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from x).op).obj ξ)
    {T : Scheme.{u}} (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj ⟨op T⟩)
    (C : ∀ {S1 S2 : Scheme.{u}} (t : S1 ⟶ S2)
      (m : S2 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin),
      (G (op S1)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op S1)))
          from ⟨⟨t ≫ m⟩⟩) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p t.op).obj
          ((G (op S2)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op S2)))
            from ⟨⟨m⟩⟩)))
    (hCform : ∀ {S1 S2 : Scheme.{u}} (t : S1 ⟶ S2)
      (m : S2 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin),
      C t m = eqToIso (hGobj (op S1) (t ≫ m)) ≪≫
        (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          (show S2 ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
            (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from m).op t.op
          (show S1 ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
            (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from t ≫ m).op rfl).app
          ξ ≪≫
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p t.op).mapIso
          (eqToIso (hGobj (op S2) m).symm))
    (Tiso : ∀ {S1 S2 : Scheme.{u}} (t : S1 ⟶ S2) (s : S2 ⟶ T)
      (m : S2 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)
      (φ : (G (op S2)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op S2)))
          from ⟨⟨m⟩⟩) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p s.op).obj y),
      (G (op S1)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op S1)))
          from ⟨⟨t ≫ m⟩⟩) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (t ≫ s).op).obj y)
    (hTform : ∀ {S1 S2 : Scheme.{u}} (t : S1 ⟶ S2) (s : S2 ⟶ T)
      (m : S2 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)
      (φ : (G (op S2)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op S2)))
          from ⟨⟨m⟩⟩) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p s.op).obj y),
      Tiso t s m φ = C t m ≪≫
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p t.op).mapIso φ ≪≫
        ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          s.op t.op (t ≫ s).op rfl).app y).symm)
    (hcohC : ∀ {R1 R2 R3 : Scheme.{u}} (r : R1 ⟶ R2) (t : R2 ⟶ R3)
      (m : R3 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin),
      eqToIso (congrArg (fun v : R1 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
          (G (op R1)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op R1)))
            from ⟨⟨v⟩⟩)) (CategoryTheory.Category.assoc r t m)) ≪≫ C r (t ≫ m) ≪≫
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p r.op).mapIso (C t m) =
      C (r ≫ t) m ≪≫
        (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          t.op r.op (r ≫ t).op rfl).app
          ((G (op R3)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op R3)))
            from ⟨⟨m⟩⟩))) :
    ∀ {R1 R2 R3 : Scheme.{u}} (r : R1 ⟶ R2) (t : R2 ⟶ R3) (s : R3 ⟶ T)
      (m : R3 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)
      (φ : (G (op R3)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op R3)))
          from ⟨⟨m⟩⟩) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p s.op).obj y),
      eqToIso (congrArg (fun v : R1 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
          (G (op R1)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op R1)))
            from ⟨⟨v⟩⟩)) (CategoryTheory.Category.assoc r t m)) ≪≫
        Tiso r (t ≫ s) (t ≫ m) (Tiso t s m φ) =
      Tiso (r ≫ t) s m φ ≪≫
        eqToIso (congrArg (fun v : R1 ⟶ T =>
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj y)
          (CategoryTheory.Category.assoc r t s)) := by
  intro R₁ R₂ R₃ r t s m φ
  rw [hTform r (t ≫ s) (t ≫ m) (Tiso t s m φ), hTform t s m φ, hTform (r ≫ t) s m φ]
  set Aiso := ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
    s.op t.op (t ≫ s).op rfl).app y) with hAiso
  set Biso := ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
    (t ≫ s).op r.op (r ≫ (t ≫ s)).op rfl).app y) with hBiso
  set Diso := ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
    s.op (r ≫ t).op ((r ≫ t) ≫ s).op rfl).app y) with hDiso
  set Eiso := ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
    t.op r.op (r ≫ t).op rfl).app
      ((G (op R₃)).obj (show ULift.{u + 1}
        (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op R₃)))
        from ⟨⟨m⟩⟩))) with hEiso
  set E'iso := ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
    t.op r.op (r ≫ t).op rfl).app
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p s.op).obj y)) with hE'iso
  set B'iso := ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
    (t ≫ s).op r.op ((r ≫ t) ≫ s).op
    (congrArg Opposite.op (Category.assoc r t s).symm)).app y) with hB'iso
  have hC' : (eqToIso (congrArg (fun v : R₁ ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
        (G (op R₁)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op R₁)))
          from ⟨⟨v⟩⟩)) (Category.assoc r t m))).hom ≫
        (C r (t ≫ m)).hom ≫
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p r.op).map (C t m).hom =
      (C (r ≫ t) m).hom ≫ Eiso.hom :=
    congrArg Iso.hom (hcohC r t m)
  have hnat' : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (r ≫ t).op).map
        φ.hom ≫ E'iso.hom =
      Eiso.hom ≫ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p r.op).map
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p t.op).map φ.hom) :=
    (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
      t.op r.op (r ≫ t).op rfl).hom.naturality φ.hom
  have hA' : B'iso.hom ≫
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p r.op).map Aiso.hom =
      Diso.hom ≫ E'iso.hom :=
    HodgeAtoms.Stack.twoFiberProduct_mapCompIso_assoc.{u, u + 1, u, u + 1} νproj.left p
      s.op t.op r.op (t ≫ s).op (r ≫ t).op ((r ≫ t) ≫ s).op rfl rfl
      (congrArg Opposite.op (Category.assoc r t s).symm) rfl y
  have hcast : ∀ {X₀ X₁ X₂ : Scheme.{u}ᵒᵖ} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂)
      (fg₁ fg₂ : X₀ ⟶ X₂) (e : fg₁ = fg₂) (h₁ : f ≫ g = fg₁) (h₂ : f ≫ g = fg₂)
      (w : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj (.mk X₀)),
      eqToHom (congrArg (fun u : X₀ ⟶ X₂ =>
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p u).obj w) e) ≫
        ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          f g fg₂ h₂).app w).hom =
      ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          f g fg₁ h₁).app w).hom := by
    intro X₀ X₁ X₂ f g fg₁ fg₂ e h₁ h₂ w
    subst e
    simp
  have hB' : (eqToIso (congrArg (fun v : R₁ ⟶ T =>
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj y)
        (Category.assoc r t s))).hom ≫ Biso.hom = B'iso.hom :=
    hcast (t ≫ s).op r.op ((r ≫ t) ≫ s).op (r ≫ (t ≫ s)).op
      (congrArg Opposite.op (Category.assoc r t s))
      (congrArg Opposite.op (Category.assoc r t s).symm) rfl y
  apply Iso.ext
  show (eqToIso (congrArg (fun v : R₁ ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
        (G (op R₁)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op R₁)))
          from ⟨⟨v⟩⟩)) (Category.assoc r t m))).hom ≫ (C r (t ≫ m)).hom ≫
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p r.op).map
        ((C t m).hom ≫
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p t.op).map φ.hom ≫
          Aiso.inv) ≫ Biso.inv =
    ((C (r ≫ t) m).hom ≫
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (r ≫ t).op).map φ.hom ≫
      Diso.inv) ≫
      (eqToIso (congrArg (fun v : R₁ ⟶ T =>
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj y)
        (Category.assoc r t s))).hom
  erw [Functor.map_comp]
  erw [Functor.map_comp]
  erw [Category.assoc
    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p r.op).map (C t m).hom)
    _ Biso.inv]
  erw [← Category.assoc
    (eqToIso (congrArg (fun v : R₁ ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
      (G (op R₁)).obj (show ULift.{u + 1}
        (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op R₁)))
        from ⟨⟨v⟩⟩)) (Category.assoc r t m))).hom
    (C r (t ≫ m)).hom _]
  erw [← Category.assoc _
    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p r.op).map (C t m).hom) _]
  erw [Category.assoc
    (eqToIso (congrArg (fun v : R₁ ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
      (G (op R₁)).obj (show ULift.{u + 1}
        (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op R₁)))
        from ⟨⟨v⟩⟩)) (Category.assoc r t m))).hom
    (C r (t ≫ m)).hom
    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p r.op).map (C t m).hom)]
  erw [hC']
  erw [Category.assoc (C (r ≫ t) m).hom Eiso.hom _]
  erw [Category.assoc
    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p r.op).map
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p t.op).map φ.hom))
    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p r.op).map Aiso.inv)
    Biso.inv]
  erw [← Category.assoc Eiso.hom
    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p r.op).map
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p t.op).map φ.hom)) _]
  erw [← hnat']
  apply (CategoryTheory.cancel_mono Biso.hom).mp
  apply (CategoryTheory.cancel_mono
    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p r.op).map Aiso.hom)).mp
  erw [← Category.assoc _
    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p r.op).map Aiso.inv)
    Biso.inv]
  erw [Category.assoc (C (r ≫ t) m).hom _ Biso.hom]
  erw [Category.assoc _ Biso.inv Biso.hom]
  erw [Iso.inv_hom_id]
  erw [Category.comp_id]
  erw [Category.assoc (C (r ≫ t) m).hom _
    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p r.op).map Aiso.hom)]
  erw [Category.assoc _
    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p r.op).map Aiso.inv)
    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p r.op).map Aiso.hom)]
  erw [← Functor.map_comp]
  erw [Iso.inv_hom_id]
  erw [CategoryTheory.Functor.map_id]
  erw [Category.comp_id]
  erw [Category.assoc _ (eqToIso (congrArg (fun v : R₁ ⟶ T =>
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj y)
      (Category.assoc r t s))).hom Biso.hom]
  erw [hB']
  erw [Category.assoc _ B'iso.hom
    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p r.op).map Aiso.hom)]
  erw [hA']
  erw [← Category.assoc _ Diso.hom E'iso.hom]
  erw [Category.assoc (C (r ≫ t) m).hom _ Diso.hom]
  erw [Category.assoc _ Diso.inv Diso.hom]
  erw [Iso.inv_hom_id]
  erw [Category.comp_id]
  erw [← Category.assoc (C (r ≫ t) m).hom
    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (r ≫ t).op).map φ.hom)
    E'iso.hom]
  exact rfl

end HodgeAtoms.Stack.IntegralSubstack
