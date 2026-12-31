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

/-- Decomposition step of the atlas-lifted essential surjectivity gluing lemma: the local
isomorphism over a morphism factoring through a chosen affine open pulls back along any
further morphism to the local isomorphism for the composite factorisation. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart.glue_affine_pull"]
theorem normalization_from_coarse_affine_library_comparison_project_model_chart_glue_affine_pull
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
    (hmcTransport : ∀ {A1 A2 A3 : Scheme.{u}} {a1 a1' : A2 ⟶ A3} (h : a1 = a1')
      (b1 : A1 ⟶ A2) {fg fg' : A1 ⟶ A3}
      (hfg : a1.op ≫ b1.op = fg.op) (hfg' : a1'.op ≫ b1.op = fg'.op) (hfg2 : fg = fg')
      (w : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj ⟨op A3⟩),
      ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          a1.op b1.op fg.op hfg).app w) =
        eqToIso (congrArg (fun v : A1 ⟶ A3 =>
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj w) hfg2) ≪≫
          ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
            a1'.op b1.op fg'.op hfg').app w) ≪≫
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p b1.op).mapIso
            (eqToIso (congrArg (fun v : A2 ⟶ A3 =>
              (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj w) h)).symm)
    (hmcApp : ∀ {A1 A2 A3 : Scheme.{u}} (a1 : A2 ⟶ A3) (b1 : A1 ⟶ A2) {c1 : A1 ⟶ A3}
      (hc : b1 ≫ a1 = c1)
      (w : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj ⟨op A3⟩),
      (Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p)) a1 b1 c1 hc w =
        (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          a1.op b1.op c1.op (congrArg Opposite.op hc)).app w) :
    ∀ {T' T'' : Scheme.{u}} (a : T' ⟶ Z) (z : Z) (h : T' ⟶ (Uz z).toScheme)
      (hh : h ≫ (Uz z).ι = a) (b : T'' ⟶ T'),
      @CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom Scheme.{u} _
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p) Z Z
          ((G (op Z)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Z)))
            from ⟨⟨x⟩⟩))
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p q.op).obj y)
          T' a a (ψiso a z h hh).hom T'' b (b ≫ a) (b ≫ a) rfl rfl =
        (ψiso (b ≫ a) z (b ≫ h) (by rw [CategoryTheory.Category.assoc, hh])).hom := by
  intro T' T'' a z h hh b
  cases hh
  have keyGen : ∀ {W : Scheme.{u}} (k : W ⟶ (Uz z).toScheme) (a1 : W ⟶ Z)
      (hh1 : k ≫ (Uz z).ι = a1)
      {m : (Uz z).toScheme ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin}
      (e : (Uz z).ι ≫ x = m)
      (φ : (G (op (Uz z).toScheme)).obj
          (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj
            (op (Uz z).toScheme))) from ⟨⟨m⟩⟩) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p
          ((Uz z).ι ≫ q).op).obj y),
      ((C a1 x).symm ≪≫
        eqToIso (congrArg (fun v : W ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
          (G (op W)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op W)))
            from ⟨⟨v⟩⟩)) (show a1 ≫ x = k ≫ m by
              rw [← hh1, CategoryTheory.Category.assoc, e])) ≪≫
        Tiso k ((Uz z).ι ≫ q) m φ ≪≫
        eqToIso (congrArg (fun v : W ⟶ T =>
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj y)
          (show k ≫ ((Uz z).ι ≫ q) = a1 ≫ q by
            rw [← CategoryTheory.Category.assoc, hh1])) ≪≫
        (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          q.op a1.op (a1 ≫ q).op rfl).app y).hom =
      @CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom Scheme.{u} _
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p) Z Z
          ((G (op Z)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Z)))
            from ⟨⟨x⟩⟩))
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p q.op).obj y)
          (Uz z).toScheme (Uz z).ι (Uz z).ι
          (((C (Uz z).ι x).symm ≪≫
            eqToIso (congrArg (fun v : (Uz z).toScheme ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
              (G (op (Uz z).toScheme)).obj (show ULift.{u + 1}
                (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj
                  (op (Uz z).toScheme))) from ⟨⟨v⟩⟩)) e) ≪≫
            φ ≪≫
            (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
              q.op (Uz z).ι.op ((Uz z).ι ≫ q).op rfl).app y).hom)
          W k a1 a1 hh1 hh1 := by
    intro W k a1 hh1 m e φ
    cases hh1
    cases e
    have hfront : (C (k ≫ (Uz z).ι) x).inv ≫
        eqToHom (congrArg (fun v : W ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
          (G (op W)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op W)))
            from ⟨⟨v⟩⟩)) (CategoryTheory.Category.assoc k (Uz z).ι x)) ≫
        (C k ((Uz z).ι ≫ x)).hom ≫
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p k.op).map φ.hom =
      ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
        (Uz z).ι.op k.op (k ≫ (Uz z).ι).op rfl).app
        ((G (op Z)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Z)))
          from ⟨⟨x⟩⟩))).hom ≫
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p k.op).map
          (C (Uz z).ι x).inv ≫
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p k.op).map φ.hom := by
      have Hh : eqToHom (congrArg (fun v : W ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
            (G (op W)).obj (show ULift.{u + 1}
              (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op W)))
              from ⟨⟨v⟩⟩)) (CategoryTheory.Category.assoc k (Uz z).ι x)) ≫
          (C k ((Uz z).ι ≫ x)).hom ≫
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p k.op).map
            (C (Uz z).ι x).hom =
        (C (k ≫ (Uz z).ι) x).hom ≫
          ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
            (Uz z).ι.op k.op (k ≫ (Uz z).ι).op rfl).app
            ((G (op Z)).obj (show ULift.{u + 1}
              (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Z)))
              from ⟨⟨x⟩⟩))).hom :=
        congrArg Iso.hom (hcohC k (Uz z).ι x)
      haveI : CategoryTheory.Epi (C (k ≫ (Uz z).ι) x).hom := by
        constructor
        intro W' g h' hh'
        have hh'' := congrArg (fun f => (C (k ≫ (Uz z).ι) x).inv ≫ f) hh'
        conv_lhs => rw [← CategoryTheory.Category.id_comp g,
          ← Iso.inv_hom_id (C (k ≫ (Uz z).ι) x),
          CategoryTheory.Category.assoc (C (k ≫ (Uz z).ι) x).inv (C (k ≫ (Uz z).ι) x).hom g, hh']
        rw [← CategoryTheory.Category.assoc (C (k ≫ (Uz z).ι) x).inv (C (k ≫ (Uz z).ι) x).hom h']
        erw [Iso.inv_hom_id, CategoryTheory.Category.id_comp]
      apply (cancel_epi (C (k ≫ (Uz z).ι) x).hom).mp
      erw [Iso.hom_inv_id_assoc]
      erw [← CategoryTheory.Category.assoc ((C (k ≫ (Uz z).ι) x).hom)
        (((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          (Uz z).ι.op k.op (k ≫ (Uz z).ι).op rfl).app
          ((G (op Z)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Z)))
            from ⟨⟨x⟩⟩))).hom)
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p k.op).map
            (C (Uz z).ι x).inv ≫
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p k.op).map φ.hom),
        ← reassoc_of% Hh]
      conv_rhs => erw [CategoryTheory.Category.assoc
        (eqToHom (congrArg (fun v : W ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
          (G (op W)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op W)))
            from ⟨⟨v⟩⟩)) (CategoryTheory.Category.assoc k (Uz z).ι x)))
        ((C k ((Uz z).ι ≫ x)).hom ≫
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p k.op).map (C (Uz z).ι x).hom)
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p k.op).map
            (C (Uz z).ι x).inv ≫
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p k.op).map φ.hom),
        CategoryTheory.Category.assoc (C k ((Uz z).ι ≫ x)).hom
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p k.op).map (C (Uz z).ι x).hom)
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p k.op).map
              (C (Uz z).ι x).inv ≫
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p k.op).map φ.hom)]
      erw [← CategoryTheory.Functor.map_comp_assoc, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp,
        CategoryTheory.Category.id_comp, CategoryTheory.Category.id_comp]
    have htail : ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
        ((Uz z).ι ≫ q).op k.op (k ≫ ((Uz z).ι ≫ q)).op rfl).app y).inv ≫
        eqToHom (congrArg (fun v : W ⟶ T =>
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj y)
          (show k ≫ ((Uz z).ι ≫ q) = (k ≫ (Uz z).ι) ≫ q by
            rw [← CategoryTheory.Category.assoc])) ≫
        ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          q.op (k ≫ (Uz z).ι).op ((k ≫ (Uz z).ι) ≫ q).op rfl).app y).hom =
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p k.op).map
        ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          q.op (Uz z).ι.op ((Uz z).ι ≫ q).op rfl).app y).hom ≫
        ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          (Uz z).ι.op k.op (k ≫ (Uz z).ι).op rfl).app
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p q.op).obj y)).inv := by
      have Hp := hPent k (Uz z).ι q y
      haveI : CategoryTheory.Epi
          ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
            ((Uz z).ι ≫ q).op k.op (k ≫ ((Uz z).ι ≫ q)).op rfl).app y).hom := by
        constructor
        intro W' g h' hh'
        have hh'' := congrArg (fun f =>
          ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
            ((Uz z).ι ≫ q).op k.op (k ≫ ((Uz z).ι ≫ q)).op rfl).app y).inv ≫ f) hh'
        simpa only [CategoryTheory.Category.assoc, Iso.inv_hom_id_assoc,
          CategoryTheory.Category.id_comp] using hh''
      haveI : CategoryTheory.Mono
          ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
            (Uz z).ι.op k.op (k ≫ (Uz z).ι).op rfl).app
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p q.op).obj y)).hom := by
        constructor
        intro W' g h' hh'
        have hh'' := congrArg (fun f => f ≫
          ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
            (Uz z).ι.op k.op (k ≫ (Uz z).ι).op rfl).app
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p q.op).obj y)).inv) hh'
        simpa using hh''
      apply (cancel_epi ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
        ((Uz z).ι ≫ q).op k.op (k ≫ ((Uz z).ι ≫ q)).op rfl).app y).hom).mp
      apply (cancel_mono ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
        (Uz z).ι.op k.op (k ≫ (Uz z).ι).op rfl).app
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p q.op).obj y)).hom).mp
      simp only [CategoryTheory.Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc,
        Iso.inv_hom_id, Iso.inv_hom_id_assoc, CategoryTheory.Category.id_comp,
        CategoryTheory.Category.comp_id]
      rw [Hp]
      simp only [eqToHom_trans_assoc, eqToHom_refl,
        CategoryTheory.Category.id_comp]
    rw [hTform k ((Uz z).ι ≫ q) ((Uz z).ι ≫ x) φ]
    erw [Stacks.CategoryTheory.Pseudofunctor.pullHom_eq_mapCompIsoApp,
      hmcApp (Uz z).ι k rfl ((G (op Z)).obj (show ULift.{u + 1}
        (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Z)))
        from ⟨⟨x⟩⟩)),
      hmcApp (Uz z).ι k rfl
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p q.op).obj y)]
    erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom,
      Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom,
      Iso.symm_hom, Iso.symm_hom, Iso.symm_hom,
      eqToIso.hom, eqToIso.hom, eqToIso.hom,
      CategoryTheory.Functor.mapIso_hom]
    simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
      eqToHom_refl, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp,
      CategoryTheory.Category.assoc]
    have abstractStep : ∀ {D : Type (u + 1)} [CategoryTheory.Category.{u} D]
        {A0 A1 A2 A3 A4 A5 A6 A7 B1 B2 B4 : D}
        (l1 : A0 ⟶ A1) (l2 : A1 ⟶ A2) (l3 : A2 ⟶ A3) (l4 : A3 ⟶ A4)
        (l5 : A4 ⟶ A5) (l6 : A5 ⟶ A6) (l7 : A6 ⟶ A7)
        (r1 : A0 ⟶ B1) (r2 : B1 ⟶ B2) (r3 : B2 ⟶ A4) (r4 : A4 ⟶ B4) (r5 : B4 ⟶ A7)
        (hfrontEq : l1 ≫ l2 ≫ l3 ≫ l4 = r1 ≫ r2 ≫ r3)
        (htailEq : l5 ≫ l6 ≫ l7 = r4 ≫ r5),
        l1 ≫ l2 ≫ ((l3 ≫ l4 ≫ l5) ≫ l6 ≫ l7) = r1 ≫ ((r2 ≫ r3 ≫ r4) ≫ r5) := by
      intro D _ A0 A1 A2 A3 A4 A5 A6 A7 B1 B2 B4 l1 l2 l3 l4 l5 l6 l7 r1 r2 r3 r4 r5
        hfrontEq htailEq
      simp only [CategoryTheory.Category.assoc]
      rw [reassoc_of% hfrontEq, htailEq]
    conv_rhs => erw [CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp]
    exact abstractStep
      (l1 := (C (k ≫ (Uz z).ι) x).inv)
      (l2 := eqToHom (congrArg (fun v : W ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
        (G (op W)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op W)))
          from ⟨⟨v⟩⟩)) (CategoryTheory.Category.assoc k (Uz z).ι x)))
      (l3 := (C k ((Uz z).ι ≫ x)).hom)
      (l4 := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p k.op).map φ.hom)
      (l5 := ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
        ((Uz z).ι ≫ q).op k.op (k ≫ ((Uz z).ι ≫ q)).op rfl).app y).inv)
      (l6 := eqToHom (congrArg (fun v : W ⟶ T =>
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj y)
        (show k ≫ ((Uz z).ι ≫ q) = (k ≫ (Uz z).ι) ≫ q by
          rw [← CategoryTheory.Category.assoc])))
      (l7 := ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
        q.op (k ≫ (Uz z).ι).op ((k ≫ (Uz z).ι) ≫ q).op rfl).app y).hom)
      (r1 := ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
        (Uz z).ι.op k.op (k ≫ (Uz z).ι).op rfl).app
        ((G (op Z)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Z)))
          from ⟨⟨x⟩⟩))).hom)
      (r2 := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p k.op).map
        (C (Uz z).ι x).inv)
      (r3 := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p k.op).map φ.hom)
      (r4 := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p k.op).map
        ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          q.op (Uz z).ι.op ((Uz z).ι ≫ q).op rfl).app y).hom)
      (r5 := ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
        (Uz z).ι.op k.op (k ≫ (Uz z).ι).op rfl).app
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p q.op).obj y)).inv)
      hfront htail
  have step_h : (ψiso (h ≫ (Uz z).ι) z h rfl).hom =
      @CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom Scheme.{u} _
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p) Z Z
          ((G (op Z)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Z)))
            from ⟨⟨x⟩⟩))
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p q.op).obj y)
          (Uz z).toScheme (Uz z).ι (Uz z).ι
          (((C (Uz z).ι x).symm ≪≫
            eqToIso (congrArg (fun v : (Uz z).toScheme ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
              (G (op (Uz z).toScheme)).obj (show ULift.{u + 1}
                (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj
                  (op (Uz z).toScheme))) from ⟨⟨v⟩⟩)) (hx z)) ≪≫
            xzIso z ≪≫
            (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
              q.op (Uz z).ι.op ((Uz z).ι ≫ q).op rfl).app y).hom)
          T' h (h ≫ (Uz z).ι) (h ≫ (Uz z).ι) rfl rfl := by
    rw [hψform (h ≫ (Uz z).ι) z h rfl]
    exact keyGen h (h ≫ (Uz z).ι) rfl (hx z) (xzIso z)
  have step_bh : (ψiso (b ≫ (h ≫ (Uz z).ι)) z (b ≫ h)
      (CategoryTheory.Category.assoc b h (Uz z).ι)).hom =
      @CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom Scheme.{u} _
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p) Z Z
          ((G (op Z)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Z)))
            from ⟨⟨x⟩⟩))
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p q.op).obj y)
          (Uz z).toScheme (Uz z).ι (Uz z).ι
          (((C (Uz z).ι x).symm ≪≫
            eqToIso (congrArg (fun v : (Uz z).toScheme ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
              (G (op (Uz z).toScheme)).obj (show ULift.{u + 1}
                (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj
                  (op (Uz z).toScheme))) from ⟨⟨v⟩⟩)) (hx z)) ≪≫
            xzIso z ≪≫
            (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
              q.op (Uz z).ι.op ((Uz z).ι ≫ q).op rfl).app y).hom)
          T'' (b ≫ h) (b ≫ (h ≫ (Uz z).ι)) (b ≫ (h ≫ (Uz z).ι))
          (CategoryTheory.Category.assoc b h (Uz z).ι)
          (CategoryTheory.Category.assoc b h (Uz z).ι) := by
    rw [hψform (b ≫ (h ≫ (Uz z).ι)) z (b ≫ h) (CategoryTheory.Category.assoc b h (Uz z).ι)]
    exact keyGen (b ≫ h) (b ≫ (h ≫ (Uz z).ι))
      (CategoryTheory.Category.assoc b h (Uz z).ι) (hx z) (xzIso z)
  rw [step_h]
  exact (CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom_pullHom
    _ _ _ _ _ _ _ _ _ _ _).trans step_bh.symm

end HodgeAtoms.Stack.IntegralSubstack
