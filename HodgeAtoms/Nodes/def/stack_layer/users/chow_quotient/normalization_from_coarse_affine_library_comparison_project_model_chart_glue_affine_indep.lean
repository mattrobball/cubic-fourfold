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
import TauCeti.AlgebraicGeometry.Sites.Fpqc
public import StacksFrontier.CategoryTheory.Sites.Descent.StrongTransDescentData

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Decomposition step of the atlas-lifted essential surjectivity gluing lemma: the local
isomorphism is independent of the chosen affine open and of the factorising morphism. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart.glue_affine_indep"]
theorem normalization_from_coarse_affine_library_comparison_project_model_chart_glue_affine_indep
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
    [inst : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).IsPrestack AlgebraicGeometry.Scheme.fppfTopology]
    (hAdapt : ∀ {Wtest : Scheme.{u}} (f g : Wtest ⟶ Z) (t : Wtest),
      ∃ V : Wtest.Opens, AlgebraicGeometry.IsAffineOpen V ∧ t ∈ V ∧
        (∃ (z : Z) (r : V.toScheme ⟶ (Uz z).toScheme), r ≫ (Uz z).ι = V.ι ≫ f) ∧
        (∃ (z' : Z) (r' : V.toScheme ⟶ (Uz z').toScheme), r' ≫ (Uz z').ι = V.ι ≫ g)) :
    ∀ {T' : Scheme.{u}} (a : T' ⟶ Z) (z z' : Z) (h : T' ⟶ (Uz z).toScheme)
      (h' : T' ⟶ (Uz z').toScheme) (hh : h ≫ (Uz z).ι = a) (hh' : h' ≫ (Uz z').ι = a),
      (ψiso a z h hh).hom = (ψiso a z' h' hh').hom := by
  have hCancel : ∀ {D : Type (u + 1)} [CategoryTheory.Category.{u} D] {P Q R S : D}
      (e : P ≅ Q) (s : S ≅ R) {f g : Q ⟶ R},
      e.hom ≫ f ≫ s.inv = e.hom ≫ g ≫ s.inv → f = g := by
    intro D _ P Q R S e s f g hfg
    haveI : CategoryTheory.IsIso e.hom := CategoryTheory.Iso.isIso_hom e
    haveI : CategoryTheory.IsIso s.inv := CategoryTheory.Iso.isIso_inv s
    haveI : CategoryTheory.Epi e.hom := CategoryTheory.IsIso.epi_of_iso e.hom
    haveI : CategoryTheory.Mono s.inv := CategoryTheory.IsIso.mono_of_iso s.inv
    refine (CategoryTheory.cancel_mono s.inv).mp ?_
    refine (CategoryTheory.cancel_epi e.hom).mp ?_
    exact hfg
  have hcover : ∀ Wt : Scheme.{u},
      CategoryTheory.Sieve.ofArrows (AlgebraicGeometry.Scheme.affineCover Wt).X
          (AlgebraicGeometry.Scheme.affineCover Wt).f ∈
        AlgebraicGeometry.Scheme.fppfTopology Wt := fun Wt =>
    AlgebraicGeometry.Scheme.zariskiTopology_le_fppfTopology Wt
      (AlgebraicGeometry.Scheme.affineCover Wt).mem_grothendieckTopology
  intro T' a z z' h h' hh hh'
  refine HodgeAtoms.Stack.hom_ext_of_cover
    (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p)
    AlgebraicGeometry.Scheme.fppfTopology inst
    (AlgebraicGeometry.Scheme.affineCover T').X (AlgebraicGeometry.Scheme.affineCover T').f
    (hcover T') (ψiso a z h hh).hom (ψiso a z' h' hh').hom ?_
  intro k
  set O := (AlgebraicGeometry.Scheme.affineCover T').X k with hOdef
  set j := (AlgebraicGeometry.Scheme.affineCover T').f k with hjdef
  haveI : AlgebraicGeometry.IsAffine O := by
    rw [hOdef]
    exact AlgebraicGeometry.Scheme.isAffine_affineCover T' k
  have hψb : (ψiso (j ≫ a) z (j ≫ h) (by rw [CategoryTheory.Category.assoc, hh])).hom =
      (ψiso (j ≫ a) z' (j ≫ h') (by rw [CategoryTheory.Category.assoc, hh'])).hom := by
    obtain ⟨hx, hEq⟩ := hAffUniq (j ≫ a) ((j ≫ a) ≫ x) ((j ≫ a) ≫ x)
      (C (j ≫ a) x ≪≫
        ψiso (j ≫ a) z (j ≫ h) (by rw [CategoryTheory.Category.assoc, hh]) ≪≫
        ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          q.op (j ≫ a).op ((j ≫ a) ≫ q).op rfl).app y).symm)
      (C (j ≫ a) x ≪≫
        ψiso (j ≫ a) z' (j ≫ h') (by rw [CategoryTheory.Category.assoc, hh']) ≪≫
        ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          q.op (j ≫ a).op ((j ≫ a) ≫ q).op rfl).app y).symm)
    have hId : eqToHom (congrArg (fun t : O ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
        (G (op O)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op O)))
          from ⟨⟨t⟩⟩)) hx) = 𝟙 _ :=
      CategoryTheory.eqToHom_refl _ _
    rw [hId] at hEq
    erw [CategoryTheory.Category.id_comp] at hEq
    simp only [CategoryTheory.Iso.trans_hom, CategoryTheory.Iso.symm_hom] at hEq
    exact (hCancel (C (j ≫ a) x)
      ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
        q.op (j ≫ a).op ((j ≫ a) ≫ q).op rfl).app y) hEq).symm
  have hPull₁ := hψpull a z h hh j
  have hPull₂ := hψpull a z' h' hh' j
  have hEq₁ := (Stacks.CategoryTheory.Pseudofunctor.pullHom_eq_mapCompIsoApp
    (F := TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p)
    (ψiso a z h hh).hom j (j ≫ a) (j ≫ a) rfl rfl).symm.trans hPull₁
  have hEq₂ := (Stacks.CategoryTheory.Pseudofunctor.pullHom_eq_mapCompIsoApp
    (F := TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p)
    (ψiso a z' h' hh').hom j (j ≫ a) (j ≫ a) rfl rfl).symm.trans hPull₂
  exact hCancel _ _ ((hEq₁.trans hψb).trans hEq₂.symm)

end HodgeAtoms.Stack.IntegralSubstack
