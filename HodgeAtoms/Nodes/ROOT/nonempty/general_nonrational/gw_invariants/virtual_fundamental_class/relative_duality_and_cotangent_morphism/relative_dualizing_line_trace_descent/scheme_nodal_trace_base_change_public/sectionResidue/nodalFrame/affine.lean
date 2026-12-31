module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.residue
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp pullbackCongr pullbackId pullbackObjUnitIso
  pullbackExteriorPowerComparison derivedStructureSheaf
  derivedPushforwardCompIso)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
set_option quotPrecheck false in
local notation "ω[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)
set_option quotPrecheck false in
/-- The quotient map of `A` by the ideal of the sequence `r`. -/
local notation "quot[" A ", " r "]" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
  (Ideal.span (Set.range (dotProductEquiv A (Fin _) r)))))
set_option quotPrecheck false in
/-- The closed subscheme of `Spec A` cut out by the sequence `r`. -/
local notation "V[" A ", " r "]" => Spec (CommRingCat.of
  (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin _) r))))

/-- On `Spec R`, the tilde of the rank-one module sends `1` to the unit global section. -/
theorem affineWedge_tildeToOpen_one (R : CommRingCat.{u}) :
    (AlgebraicGeometry.tilde.toOpen (ModuleCat.of R R) ⊤ (1 : R) : Γ(Spec R, ⊤)) =
      (1 : Γ(Spec R, ⊤)) := by
  change (Scheme.ΓSpecIso R).inv.hom 1 = (1 : Γ(Spec R, ⊤))
  exact map_one (Scheme.ΓSpecIso R).inv.hom

/-- The square chase for the affine frame transport: composing the transport map with the
inverse comparison cancels the exterior power and pullback composition comparisons. -/
theorem affineWedge_square_chase
    {C P : Scheme.{u}} {A : CommRingCat.{u}}
    (i : C ⟶ P) (a : Spec A ⟶ P)
    {Y : Scheme.{u}} (q : Y ⟶ Spec A) (k : Y ⟶ C)
    (sq : IsPullback k q i a)
    {H : P.Modules} {T : P.Modules} {D : C.Modules}
    (χ : (pullback i).obj H ≅ D) (e : H ≅ T)
    (t : (pullback a).obj T ≅ 𝟙_ (Spec A).Modules) :
    ((pullbackComp q a).hom.app H ≫ (pullbackCongr sq.w).inv.app H ≫
      (pullbackComp k i).inv.app H ≫ (pullback k).map χ.hom) ≫
      ((pullback k).mapIso (χ.symm ≪≫ (pullback i).mapIso e) ≪≫
        (pullbackComp k i).app T ≪≫ (pullbackCongr sq.w).app T ≪≫
        ((pullbackComp q a).app T).symm ≪≫
        (pullback q).mapIso t ≪≫ pullbackObjUnitIso q).hom =
      (pullback q).map ((pullback a).map e.hom ≫ t.hom) ≫
        (pullbackObjUnitIso q).hom := by
  simp only [Category.assoc, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Iso.app_hom, Iso.app_inv, Functor.map_comp]
  rw [← Functor.map_comp_assoc (pullback k) χ.hom χ.inv]
  rw [Iso.hom_inv_id]
  rw [show (pullback k).map (𝟙 ((pullback i).obj H)) = 𝟙 _ from
    CategoryTheory.Functor.map_id (pullback k) ((pullback i).obj H)]
  rw [Category.id_comp]
  erw [← NatTrans.naturality_assoc (pullbackComp k i).inv e.hom]
  simp only [Iso.inv_hom_id_app_assoc]
  erw [← NatTrans.naturality_assoc (pullbackCongr sq.w).inv e.hom]
  simp only [Iso.inv_hom_id_app_assoc]
  erw [← NatTrans.naturality_assoc (pullbackComp q a).hom e.hom]
  simp only [Iso.hom_inv_id_app_assoc]
  rfl

/-- A section normalized on an affine chart stays normalized after transport around a square. -/
theorem affineWedge_frame_pullback {C P S : Scheme.{u}} {A : CommRingCat.{u}}
    (p : P ⟶ S) (i : C ⟶ P) (a : Spec A ⟶ P) [IsOpenImmersion a]
    {c : ℕ} (r : Fin c → A) (t₀ : A)
    (k : V[A,r] ⟶ C) (sq : IsPullback k quot[A,r] i a)
    {T : P.Modules}
    (e : (SheafOfModules.exteriorPower P.sheaf (c + 1)).obj (relativeDifferentialSheaf p) ≅ T)
    (t : (pullback a).obj T ≅ tilde (ModuleCat.of A A))
    (ht : IsFrameOfSection a t (e.hom.val.app (op (a ''ᵁ ⊤))
      (affineChartWedge p a (Fin.snoc r t₀ : Fin (c + 1) → A))))
    (hχ : IsIso ((pullbackExteriorPowerComparison i (c + 1)).app (relativeDifferentialSheaf p))) :
    let q := quot[A, r]
    let B := A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
    let Y := Spec (CommRingCat.of B)
    let D := (SheafOfModules.exteriorPower C.sheaf (c + 1)).obj ((pullback i).obj (relativeDifferentialSheaf p))
    let χ := (pullbackExteriorPowerComparison i (c + 1)).app (relativeDifferentialSheaf p)
    let H := (SheafOfModules.exteriorPower P.sheaf (c + 1)).obj (relativeDifferentialSheaf p)
    let w := affineChartWedge p a (Fin.snoc r t₀ : Fin (c + 1) → A)
    let z := a.pullbackSectionsLE H (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge w
    let δ := ((pullbackComp q a).hom.app H ≫ (pullbackCongr sq.w).inv.app H ≫
      (pullbackComp k i).inv.app H ≫ (pullback k).map
        ((pullbackExteriorPowerComparison i (c + 1)).app (relativeDifferentialSheaf p))).app ⊤ (q.pullbackSections ((pullback a).obj H) ⊤ z)
    let eD : (pullback k).obj D ≅ 𝟙_ Y.Modules :=
      (pullback k).mapIso ((@asIso _ _ _ _ χ hχ).symm ≪≫ (pullback i).mapIso e) ≪≫
        (pullbackComp k i).app T ≪≫ (pullbackCongr sq.w).app T ≪≫
        ((pullbackComp q a).app T).symm ≪≫
        (pullback q).mapIso (t ≪≫ tildeSelf) ≪≫ pullbackObjUnitIso q
    (eD ≪≫ tildeSelf.symm).hom.app ⊤ δ = tilde.toOpen (R := CommRingCat.of B) (ModuleCat.of B B) ⊤ (1 : B) := by
  dsimp only
  let H := (SheafOfModules.exteriorPower P.sheaf (c + 1)).obj (relativeDifferentialSheaf p)
  let D := (SheafOfModules.exteriorPower C.sheaf (c + 1)).obj ((pullback i).obj (relativeDifferentialSheaf p))
  let χ : (pullback i).obj H ⟶ D := (pullbackExteriorPowerComparison i (c + 1)).app (relativeDifferentialSheaf p)
  let χI : (pullback i).obj H ≅ D := @asIso _ _ _ _ χ hχ
  let ht' : (pullback a).obj T ≅ 𝟙_ (Spec A).Modules := t ≪≫ tildeSelf
  let w := affineChartWedge p a (Fin.snoc r t₀ : Fin (c + 1) → A)
  let z := a.pullbackSectionsLE H (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge w
  let M := (pullbackComp (quot[A,r]) a).hom.app H ≫ (pullbackCongr sq.w).inv.app H ≫
      (pullbackComp k i).inv.app H ≫ (pullback k).map χI.hom
  let δ := M.app ⊤ ((quot[A,r]).pullbackSections ((pullback a).obj H) ⊤ z)
  let eD : (pullback k).obj D ≅ 𝟙_ (V[A,r]).Modules :=
      (pullback k).mapIso (χI.symm ≪≫ (pullback i).mapIso e) ≪≫
        (pullbackComp k i).app T ≪≫ (pullbackCongr sq.w).app T ≪≫
        ((pullbackComp (quot[A,r]) a).app T).symm ≪≫
        (pullback (quot[A,r])).mapIso ht' ≪≫ pullbackObjUnitIso (quot[A,r])
  change (eD ≪≫ tildeSelf.symm).hom.app ⊤ δ =
    tilde.toOpen (R := CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
      (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
        (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⊤
      (1 : A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
  have htilde : (AlgebraicGeometry.tildeSelf (R := CommRingCat.of
      (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))).symm.hom = 𝟙 _ := rfl
  have hcomp : (eD ≪≫ (AlgebraicGeometry.tildeSelf (R := CommRingCat.of
      (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))).symm).hom = eD.hom := by
    rw [Iso.trans_hom, AlgebraicGeometry.tildeSelf]
    change eD.hom ≫ 𝟙 _ = eD.hom
    exact Category.comp_id eD.hom
  rw [hcomp]
  have app_comp : ∀ {X : Scheme.{u}} {M N K : X.Modules} (φ : M ⟶ N) (ψ : N ⟶ K)
      (U : X.Opens) (s : Γ(M,U)),
      (Scheme.Modules.Hom.app (φ ≫ ψ) U) s =
        Scheme.Modules.Hom.app ψ U (Scheme.Modules.Hom.app φ U s) := by
    intro X M N K φ ψ U s
    rw [Scheme.Modules.Hom.comp_app]
    exact ConcreteCategory.comp_apply (Scheme.Modules.Hom.app φ U) (Scheme.Modules.Hom.app ψ U) s
  have app_id : ∀ {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) (s : Γ(M,U)),
      (Scheme.Modules.Hom.app (𝟙 M) U) s = s := by
    intro X M U s
    rw [Scheme.Modules.Hom.id_app]
    rfl
  let eA : (pullback a).obj H ⟶ 𝟙_ (Spec A).Modules :=
    (pullback a).map e.hom ≫ ht'.hom
  have hchase := affineWedge_square_chase (i := i) (a := a) (q := quot[A,r]) (k := k)
    sq χI e ht'
  have hstep : eD.hom.app ⊤ δ =
      ((pullback (quot[A,r])).map eA ≫ (pullbackObjUnitIso (quot[A,r])).hom).app ⊤
        ((quot[A,r]).pullbackSections ((pullback a).obj H) ⊤ z) := by
    dsimp only [δ]
    rw [← app_comp M eD.hom ⊤ ((quot[A,r]).pullbackSections ((pullback a).obj H) ⊤ z)]
    dsimp only [M, eD]
    rw [hchase]
  refine Eq.trans hstep ?_
  have hRHS : ((pullback (quot[A,r])).map eA ≫ (pullbackObjUnitIso (quot[A,r])).hom).app ⊤
        ((quot[A,r]).pullbackSections ((pullback a).obj H) ⊤ z) =
      (pullbackObjUnitIso (quot[A,r])).hom.app ⊤
        ((quot[A,r]).pullbackSections (𝟙_ (Spec A).Modules) ⊤ (eA.app ⊤ z)) := by
    rw [app_comp ((pullback (quot[A,r])).map eA) (pullbackObjUnitIso (quot[A,r])).hom ⊤
      ((quot[A,r]).pullbackSections ((pullback a).obj H) ⊤ z)]
    exact congrArg (fun x => (pullbackObjUnitIso (quot[A,r])).hom.app ⊤ x)
      (Scheme.Hom.pullbackSections_naturality (quot[A,r]) ((pullback a).obj H) ⊤ eA z)
  rw [hRHS]
  have hframe : IsFrameOfSection a t (e.hom.val.app (op (a ''ᵁ ⊤)) w) := ht
  have hval : (Scheme.Modules.Hom.app e.hom (a ''ᵁ ⊤)) w =
      e.hom.val.app (op (a ''ᵁ ⊤)) w := rfl
  have heA : eA.app ⊤ z = ((1 : Γ(Spec A, ⊤)) : Γ(𝟙_ (Spec A).Modules, ⊤)) := by
    have h1 : eA.app ⊤ z =
        tildeSelf.hom.app ⊤ (t.hom.app ⊤ (((pullback a).map e.hom).app ⊤ z)) := by
      dsimp only [eA, ht']
      rw [Iso.trans_hom]
      rw [app_comp ((pullback a).map e.hom) (t.hom ≫ tildeSelf.hom) ⊤ z]
      rw [app_comp t.hom tildeSelf.hom ⊤ (((pullback a).map e.hom).app ⊤ z)]
    have h2 : tildeSelf.hom.app ⊤ (t.hom.app ⊤ (((pullback a).map e.hom).app ⊤ z)) =
        tildeSelf.hom.app ⊤ (t.hom.app ⊤
          (a.pullbackSectionsLE T (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge
            (Scheme.Modules.Hom.app e.hom (a ''ᵁ ⊤) w))) := by
      dsimp only [z]
      erw [Scheme.Hom.pullbackSectionsLE_naturality a H (a ''ᵁ ⊤) ⊤
        (a.preimage_image_eq ⊤).ge e.hom w]
    have h3 : tildeSelf.hom.app ⊤ (t.hom.app ⊤
          (a.pullbackSectionsLE T (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge
            (Scheme.Modules.Hom.app e.hom (a ''ᵁ ⊤) w))) =
        tildeSelf.hom.app ⊤ (tilde.toOpen (ModuleCat.of A A) ⊤ (1 : A)) := by
      rw [hval]
      rw [(isFrameOfSection_iff a t (e.hom.val.app (op (a ''ᵁ ⊤)) w)).mp hframe]
    have h4 : tildeSelf.hom.app ⊤ (tilde.toOpen (ModuleCat.of A A) ⊤ (1 : A)) =
        ((1 : Γ(Spec A, ⊤)) : Γ(𝟙_ (Spec A).Modules, ⊤)) := by
      rw [show (AlgebraicGeometry.tildeSelf (R := A)).hom = 𝟙 _ from rfl]
      exact (app_id (tilde (ModuleCat.of A A)) ⊤
        (tilde.toOpen (ModuleCat.of A A) ⊤ (1 : A))).trans
        (affineWedge_tildeToOpen_one A)
    exact h1.trans (h2.trans (h3.trans h4))
  rw [heA]
  have hfin : (pullbackObjUnitIso (quot[A,r])).hom.app ⊤
        ((quot[A,r]).pullbackSections (𝟙_ (Spec A).Modules) ⊤ (1 : Γ(Spec A, ⊤))) =
      (1 : Γ(V[A,r], ⊤)) := by
    erw [← Scheme.Hom.pullbackObjUnitIso_inv_app_one (g := quot[A,r])]
    erw [← app_comp (pullbackObjUnitIso (quot[A,r])).inv (pullbackObjUnitIso (quot[A,r])).hom ⊤
      (1 : Γ(V[A,r], ⊤))]
    rw [Iso.inv_hom_id]
    exact app_id (𝟙_ (V[A,r]).Modules) ⊤ (1 : Γ(V[A,r], ⊤))
  rw [hfin]
  rw [affineWedge_tildeToOpen_one]

end HodgeAtoms

