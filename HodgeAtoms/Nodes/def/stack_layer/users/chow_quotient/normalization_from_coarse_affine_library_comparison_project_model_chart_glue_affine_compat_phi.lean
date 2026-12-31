module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import StacksFrontier.AlgebraicGeometry.Stacks.NormalizationBaseChange
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.map_comp_iso_assoc
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.cover_amalgamation
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.local_smallness_homs_cover_injective
import StacksFrontier.AlgebraicGeometry.Gluing.AffineCompatible
import StacksFrontier.AlgebraicGeometry.Limits.ContainingRangeAtStep
public import StacksFrontier.CategoryTheory.Sites.Descent.StrongTransDescentData
import TauCeti.AlgebraicGeometry.Sites.Fpqc

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Decomposition step of the atlas-lifted essential surjectivity gluing lemma: the glued
isomorphism is compatible along `q`. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart.glue_affine_compat_phi"]
theorem normalization_from_coarse_affine_library_comparison_project_model_chart_glue_affine_compat_phi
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
    {T Z : Scheme.{u}} (q : Z ⟶ T)
    (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj ⟨op T⟩)
    (hAffUniq : ∀ {Aaff : Scheme.{u}} [IsAffine Aaff] (a : Aaff ⟶ Z)
        (x₁ x₂ : Aaff ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)
        (φ₁ : (G (op Aaff)).obj
          (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj
            (op Aaff))) from ⟨⟨x₁⟩⟩) ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (a ≫ q).op).obj y)
        (φ₂ : (G (op Aaff)).obj
          (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj
            (op Aaff))) from ⟨⟨x₂⟩⟩) ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (a ≫ q).op).obj y),
      ∃ hx : x₁ = x₂,
        eqToHom (congrArg (fun t : Aaff ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
            (G (op Aaff)).obj
          (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj
            (op Aaff))) from ⟨⟨t⟩⟩)) hx) ≫ φ₂.hom = φ₁.hom)
    (Uz : ∀ z : Z, Z.Opens)
    (hUzAff : ∀ z : Z, AlgebraicGeometry.IsAffineOpen (Uz z))
    (hUzMem : ∀ z : Z, z ∈ Uz z)
    (xz : ∀ z : Z, (Uz z).toScheme ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)
    (xzIso : ∀ z : Z, (G (op (Uz z).toScheme)).obj
        (show ULift.{u + 1} (Discrete ((yoneda.obj
          (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (Uz z).toScheme))) from ⟨⟨xz z⟩⟩) ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p
        ((Uz z).ι ≫ q).op).obj y)
    (x : Z ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)
    (hx : ∀ z : Z, (Uz z).ι ≫ x = xz z)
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
    (ψiso : ∀ {T' : Scheme.{u}} (a : T' ⟶ Z) (z : Z) (h : T' ⟶ (Uz z).toScheme)
      (hh : h ≫ (Uz z).ι = a),
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p a.op).obj
          ((G (op Z)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Z)))
            from ⟨⟨x⟩⟩)) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p a.op).obj
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p q.op).obj y))
    (hψform : ∀ {T' : Scheme.{u}} (a : T' ⟶ Z) (z : Z) (h : T' ⟶ (Uz z).toScheme)
      (hh : h ≫ (Uz z).ι = a),
      ψiso a z h hh = (C a x).symm ≪≫
        eqToIso (congrArg (fun v : T' ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
          (G (op T')).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T')))
            from ⟨⟨v⟩⟩)) (show a ≫ x = h ≫ xz z by rw [← hh, CategoryTheory.Category.assoc, hx z])) ≪≫
        Tiso h ((Uz z).ι ≫ q) (xz z) (xzIso z) ≪≫
        eqToIso (congrArg (fun v : T' ⟶ T =>
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj y)
          (show h ≫ ((Uz z).ι ≫ q) = a ≫ q by rw [← CategoryTheory.Category.assoc, hh])) ≪≫
        (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          q.op a.op (a ≫ q).op rfl).app y)
    (φiso : (G (op Z)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Z)))
            from ⟨⟨x⟩⟩) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p q.op).obj y)
    (hφpull : ∀ {T' : Scheme.{u}} (a : T' ⟶ Z) (z : Z) (h : T' ⟶ (Uz z).toScheme)
      (hh : h ≫ (Uz z).ι = a),
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p a.op).map φiso.hom =
        (ψiso a z h hh).hom)
    (hψpull : ∀ {T' T'' : Scheme.{u}} (a : T' ⟶ Z) (z : Z) (h : T' ⟶ (Uz z).toScheme)
      (hh : h ≫ (Uz z).ι = a) (b : T'' ⟶ T'),
      @CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom Scheme.{u} _
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p) Z Z
          ((G (op Z)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Z)))
            from ⟨⟨x⟩⟩))
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p q.op).obj y)
          T' a a (ψiso a z h hh).hom T'' b (b ≫ a) (b ≫ a) rfl rfl =
        (ψiso (b ≫ a) z (b ≫ h) (by rw [CategoryTheory.Category.assoc, hh])).hom)
    (hψindep : ∀ {T' : Scheme.{u}} (a : T' ⟶ Z) (z z' : Z) (h : T' ⟶ (Uz z).toScheme)
      (h' : T' ⟶ (Uz z').toScheme) (hh : h ≫ (Uz z).ι = a) (hh' : h' ≫ (Uz z').ι = a),
      (ψiso a z h hh).hom = (ψiso a z' h' hh').hom)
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
            from ⟨⟨m⟩⟩)))
    (hcohT : ∀ {R1 R2 R3 : Scheme.{u}} (r : R1 ⟶ R2) (t : R2 ⟶ R3) (s : R3 ⟶ T)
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
          (CategoryTheory.Category.assoc r t s)))
    (hCresp : ∀ {R1 R2 : Scheme.{u}} (r : R1 ⟶ R2)
      {m1 m2 : R2 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin} (h : m1 = m2),
      eqToIso (congrArg (fun v : R1 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
          (G (op R1)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op R1)))
            from ⟨⟨v⟩⟩)) (congrArg (fun v => r ≫ v) h)) ≪≫ C r m2 =
      C r m1 ≪≫ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p r.op).mapIso
        (eqToIso (congrArg (fun v : R2 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
          (G (op R2)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op R2)))
            from ⟨⟨v⟩⟩)) h)))
    (hTtransport : ∀ {R1 R2 : Scheme.{u}} {t1 t2 : R1 ⟶ R2} (h : t1 = t2)
      (s : R2 ⟶ T) (m : R2 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)
      (φ : (G (op R2)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op R2)))
          from ⟨⟨m⟩⟩) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p s.op).obj y),
      Tiso t1 s m φ =
        eqToIso (congrArg (fun v : R1 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
            (G (op R1)).obj (show ULift.{u + 1}
              (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op R1)))
              from ⟨⟨v⟩⟩)) (show t1 ≫ m = t2 ≫ m by rw [h])) ≪≫ Tiso t2 s m φ ≪≫
          eqToIso (congrArg (fun v : R1 ⟶ T =>
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj y)
            (show t2 ≫ s = t1 ≫ s by rw [h])))
    (hPent : ∀ {R1 R2 R3 Tt : Scheme.{u}} (r : R1 ⟶ R2) (t : R2 ⟶ R3) (s : R3 ⟶ Tt)
      (w : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj ⟨op Tt⟩),
      ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          s.op (r ≫ t).op ((r ≫ t) ≫ s).op rfl).app w).hom ≫
        (((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          t.op r.op (r ≫ t).op rfl).app
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p s.op).obj w)).hom) =
      eqToHom (congrArg (fun v : R1 ⟶ Tt =>
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj w)
        (CategoryTheory.Category.assoc r t s)) ≫
        ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          (t ≫ s).op r.op (r ≫ (t ≫ s)).op rfl).app w).hom ≫
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p r.op).map
          (((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
            s.op t.op (t ≫ s).op rfl).app w).hom))
    (hmcNat : ∀ {A1 A2 A3 : Scheme.{u}} (a : A2 ⟶ A3) (b : A1 ⟶ A2) {fg : A1 ⟶ A3}
      (hfg : a.op ≫ b.op = fg.op)
      {w1 w2 : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj ⟨op A3⟩}
      (θ : w1 ≅ w2),
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p fg.op).mapIso θ ≪≫
          ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
            a.op b.op fg.op hfg).app w2) =
        ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          a.op b.op fg.op hfg).app w1) ≪≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p a.op) ⋙
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p b.op)).mapIso θ)
    [inst : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).IsPrestack AlgebraicGeometry.Scheme.fppfTopology] :
    (∀ {W : Scheme.{u}} (f g : W ⟶ Z) (hfgq : f ≫ q = g ≫ q) (hfgm : f ≫ x = g ≫ x),
        (eqToIso (hGobj (op W) (f ≫ x)) ≪≫
          (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
            (show Z ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
              (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from x).op f.op
            (show W ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
              (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from f ≫ x).op rfl).app
            ξ ≪≫
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p f.op).mapIso
            (eqToIso (hGobj (op Z) x).symm)).hom ≫
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p f.op).map
            φiso.hom ≫
          ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p q.op f.op
            (f ≫ q).op rfl).app y).inv =
        eqToHom (congrArg (fun t : W ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
            (G (op W)).obj (show ULift.{u + 1}
              (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op W)))
              from ⟨⟨t⟩⟩)) hfgm) ≫
          (eqToIso (hGobj (op W) (g ≫ x)) ≪≫
            (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
              (show Z ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
                (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from x).op g.op
              (show W ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
                (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from g ≫ x).op rfl).app
              ξ ≪≫
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p g.op).mapIso
              (eqToIso (hGobj (op Z) x).symm)).hom ≫
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p g.op).map
            φiso.hom ≫
          ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p q.op g.op
            (g ≫ q).op rfl).app y).inv ≫
          eqToHom (congrArg (fun t : W ⟶ T =>
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p t.op).obj y)
            hfgq).symm) := by
  have hcover : ∀ Wt : Scheme.{u},
      CategoryTheory.Sieve.ofArrows (AlgebraicGeometry.Scheme.affineCover Wt).X
          (AlgebraicGeometry.Scheme.affineCover Wt).f ∈
        AlgebraicGeometry.Scheme.fppfTopology Wt := fun Wt =>
    AlgebraicGeometry.Scheme.zariskiTopology_le_fppfTopology Wt
      (AlgebraicGeometry.Scheme.affineCover Wt).mem_grothendieckTopology
  have huniq : ∀ {Wt : Scheme.{u}} (a : Wt ⟶ Z)
      (θ₁ θ₂ : (G (op Wt)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Wt)))
          from ⟨⟨a ≫ x⟩⟩) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (a ≫ q).op).obj y),
      θ₁.hom = θ₂.hom := by
    intro Wt a θ₁ θ₂
    refine HodgeAtoms.Stack.hom_ext_of_cover
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p)
      AlgebraicGeometry.Scheme.fppfTopology inst
      (AlgebraicGeometry.Scheme.affineCover Wt).X (AlgebraicGeometry.Scheme.affineCover Wt).f
      (hcover Wt) θ₁.hom θ₂.hom ?_
    intro k
    set O := (AlgebraicGeometry.Scheme.affineCover Wt).X k with hOdef
    set j := (AlgebraicGeometry.Scheme.affineCover Wt).f k with hjdef
    haveI : AlgebraicGeometry.IsAffine O := by
      rw [hOdef]
      exact AlgebraicGeometry.Scheme.isAffine_affineCover Wt k
    obtain ⟨hx, hEq⟩ := hAffUniq (j ≫ a) ((j ≫ a) ≫ x) ((j ≫ a) ≫ x)
      (eqToIso (congrArg (fun v : O ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
          (G (op O)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op O)))
            from ⟨⟨v⟩⟩)) (CategoryTheory.Category.assoc j a x)) ≪≫
        Tiso j (a ≫ q) (a ≫ x) θ₁ ≪≫
        eqToIso (congrArg (fun v : O ⟶ T =>
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj y)
          (CategoryTheory.Category.assoc j a q).symm))
      (eqToIso (congrArg (fun v : O ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
          (G (op O)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op O)))
            from ⟨⟨v⟩⟩)) (CategoryTheory.Category.assoc j a x)) ≪≫
        Tiso j (a ≫ q) (a ≫ x) θ₂ ≪≫
        eqToIso (congrArg (fun v : O ⟶ T =>
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj y)
          (CategoryTheory.Category.assoc j a q).symm))
    have hId : eqToHom (congrArg (fun v : O ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
        (G (op O)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op O)))
          from ⟨⟨v⟩⟩)) hx) = 𝟙 _ :=
      CategoryTheory.eqToHom_refl _ _
    have hφ : ∀ θ : (G (op Wt)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Wt)))
          from ⟨⟨a ≫ x⟩⟩) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (a ≫ q).op).obj y,
        (eqToIso (congrArg (fun v : O ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
            (G (op O)).obj (show ULift.{u + 1}
              (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op O)))
              from ⟨⟨v⟩⟩)) (CategoryTheory.Category.assoc j a x)) ≪≫
          Tiso j (a ≫ q) (a ≫ x) θ ≪≫
          eqToIso (congrArg (fun v : O ⟶ T =>
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj y)
            (CategoryTheory.Category.assoc j a q).symm)).hom =
        (eqToIso (congrArg (fun v : O ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
            (G (op O)).obj (show ULift.{u + 1}
              (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op O)))
              from ⟨⟨v⟩⟩)) (CategoryTheory.Category.assoc j a x))).hom ≫
          (C j (a ≫ x)).hom ≫
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p j.op).map θ.hom ≫
          ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
            (a ≫ q).op j.op (j ≫ (a ≫ q)).op rfl).app y).inv ≫
          (eqToIso (congrArg (fun v : O ⟶ T =>
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj y)
            (CategoryTheory.Category.assoc j a q).symm)).hom := by
      intro θ
      rw [hTform j (a ≫ q) (a ≫ x) θ]
      erw [CategoryTheory.Iso.trans_hom, CategoryTheory.Iso.trans_hom,
        CategoryTheory.Iso.trans_hom, CategoryTheory.Iso.trans_hom,
        CategoryTheory.Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
        CategoryTheory.Category.assoc (C j (a ≫ x)).hom
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p j.op).map θ.hom ≫
            ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
              (a ≫ q).op j.op (j ≫ (a ≫ q)).op rfl).app y).inv)
          (eqToIso (congrArg (fun v : O ⟶ T =>
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj y)
            (CategoryTheory.Category.assoc j a q).symm)).hom,
        CategoryTheory.Category.assoc
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p j.op).map θ.hom)
          (((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
              (a ≫ q).op j.op (j ≫ (a ≫ q)).op rfl).app y).inv)
          (eqToIso (congrArg (fun v : O ⟶ T =>
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj y)
            (CategoryTheory.Category.assoc j a q).symm)).hom]
      rfl
    have hEq' : (eqToIso (congrArg (fun v : O ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
            (G (op O)).obj (show ULift.{u + 1}
              (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op O)))
              from ⟨⟨v⟩⟩)) (CategoryTheory.Category.assoc j a x)) ≪≫
          Tiso j (a ≫ q) (a ≫ x) θ₂ ≪≫
          eqToIso (congrArg (fun v : O ⟶ T =>
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj y)
            (CategoryTheory.Category.assoc j a q).symm)).hom =
        (eqToIso (congrArg (fun v : O ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
            (G (op O)).obj (show ULift.{u + 1}
              (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op O)))
              from ⟨⟨v⟩⟩)) (CategoryTheory.Category.assoc j a x)) ≪≫
          Tiso j (a ≫ q) (a ≫ x) θ₁ ≪≫
          eqToIso (congrArg (fun v : O ⟶ T =>
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj y)
            (CategoryTheory.Category.assoc j a q).symm)).hom := by
      rw [hId] at hEq
      erw [CategoryTheory.Category.id_comp] at hEq
      exact hEq
    rw [hφ θ₂, hφ θ₁] at hEq'
    haveI : CategoryTheory.IsIso (C j (a ≫ x)).hom :=
      CategoryTheory.Iso.isIso_hom _
    haveI : CategoryTheory.IsIso (eqToIso (congrArg
        (fun v : O ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
          (G (op O)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op O)))
            from ⟨⟨v⟩⟩)) (CategoryTheory.Category.assoc j a x))).hom :=
      CategoryTheory.Iso.isIso_hom _
    haveI : CategoryTheory.IsIso
        ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          (a ≫ q).op j.op (j ≫ (a ≫ q)).op rfl).app y).inv :=
      CategoryTheory.Iso.isIso_inv _
    haveI : CategoryTheory.IsIso (eqToIso (congrArg (fun v : O ⟶ T =>
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj y)
          (CategoryTheory.Category.assoc j a q).symm)).hom :=
      CategoryTheory.Iso.isIso_hom _
    haveI : CategoryTheory.Epi (C j (a ≫ x)).hom :=
      CategoryTheory.IsIso.epi_of_iso _
    haveI : CategoryTheory.Epi (eqToIso (congrArg
        (fun v : O ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
          (G (op O)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op O)))
            from ⟨⟨v⟩⟩)) (CategoryTheory.Category.assoc j a x))).hom :=
      CategoryTheory.IsIso.epi_of_iso _
    haveI : CategoryTheory.Mono
        ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          (a ≫ q).op j.op (j ≫ (a ≫ q)).op rfl).app y).inv :=
      CategoryTheory.IsIso.mono_of_iso _
    haveI : CategoryTheory.Mono (eqToIso (congrArg (fun v : O ⟶ T =>
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj y)
          (CategoryTheory.Category.assoc j a q).symm)).hom :=
      CategoryTheory.IsIso.mono_of_iso _
    have hEq2 : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p j.op).map θ₂.hom =
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p j.op).map θ₁.hom := by
      refine (CategoryTheory.cancel_mono
        (((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
            (a ≫ q).op j.op (j ≫ (a ≫ q)).op rfl).app y).inv ≫
          (eqToIso (congrArg (fun v : O ⟶ T =>
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj y)
            (CategoryTheory.Category.assoc j a q).symm)).hom)).mp ?_
      refine (CategoryTheory.cancel_epi (C j (a ≫ x)).hom).mp ?_
      refine (CategoryTheory.cancel_epi
        ((eqToIso (congrArg (fun v : O ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
            (G (op O)).obj (show ULift.{u + 1}
              (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op O)))
              from ⟨⟨v⟩⟩)) (CategoryTheory.Category.assoc j a x))).hom)).mp ?_
      exact hEq'
    exact hEq2.symm
  intro Wt f g hfgq hfgm
  exact huniq f
    (CategoryTheory.Limits.CategoricalPullback.mkIso (CategoryTheory.asIso _)
      (CategoryTheory.asIso _) _)
    (CategoryTheory.Limits.CategoricalPullback.mkIso (CategoryTheory.asIso _)
      (CategoryTheory.asIso _) _)

end HodgeAtoms.Stack.IntegralSubstack
