module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_fibre_test
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_legs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_point
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack HodgeAtoms.SchemeEtaleZariski
open scoped AlgebraicGeometry MonoidalCategory Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false in
local notation "IdAt" Y:arg =>
  let F := (schemeStack Y).toSchPseudofunctor
  (⟨AlgSpace.ofScheme.obj Y, 𝟙 F,
    isRepresentableWith_strongTrans_id (U := Y) (P := @Etale) (fun _ => inferInstance)⟩ :
    AlgebraicSpaceEtaleObject F)
open CategoryTheory.Sheaf Functor.Monoidal
set_option quotPrecheck false in
local notation "Sch" X:arg => (schemeStack X).toSchPseudofunctor
namespace Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "St" => StackInGroupoids.toSchPseudofunctor
theorem bigJFixed_loop_coordinate_test {T : CommRingCat.{0}} {S₀ : Scheme.{0}} {N S Q Z Y R C : StackInGroupoids.{0}}
    (hN : IsDeligneMumford N) (hQ : IsDeligneMumford Q) (hZ : IsDeligneMumford Z)
    (hS : IsAlgebraicStack S) (hY : IsAlgebraicStack Y)
    (hR : IsAlgebraicStack R)
    {v : St N ⟶ St S} {w : St Z ⟶ St Y} {s : Sch (Spec T) ⟶ St R}
    {n : St Z ⟶ St N} {b : St Y ⟶ St S} {r : St Q ⟶ St N} {t : Sch (Spec T) ⟶ St Q}
    {j : Sch (Spec T) ⟶ St Z} {φ₁ φ₂ : St R ⟶ St Y}
    (e : n ≫ v ≅ id w ≫ b)
    (c₁ : (show Sch (Spec T) ⟶ St Z from j) ≫ (show St Z ⟶ St Y from w) ≅ (show Sch (Spec T) ⟶ St R from s) ≫ (show St R ⟶ St Y from φ₁)) (c₂ : (show Sch (Spec T) ⟶ St Z from j) ≫ (show St Z ⟶ St Y from w) ≅ (show Sch (Spec T) ⟶ St R from s) ≫ (show St R ⟶ St Y from φ₂))
    (E : RelativeDmCotangentPresentation v) (B : RelativeDmCotangentPresentation (r ≫ v))
    (P : RelativeDmCotangentPresentation (show St Z ⟶ St Y from w)) (J : RelativeDmCotangentPresentation (show Sch (Spec T) ⟶ St R from s))
    (hC : IsAlgebraicStack C) {q : St Q ⟶ St C} {g : St S ⟶ St C}
    (η : q ≅ q) (d : q ≅ (r ≫ v) ≫ g)
    (legs : ∀ (u : id j ≫ id w ≅ id s ≫ id φ₁) (v' : id j ≫ id w ≅ id s ≫ id φ₂),
      Nonempty (BigJFixedLoopLegs (t := t) d e u v' η))
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hb : IsRepresentableWith (HoldsViaSome @Smooth) (φ₁ ≫ b))
    (G : RelativeDmCotangentPresentation q)
    {K : DerivedCategory (DifferentialStackModules Q)} (k : K ⟶ G.cotangentObject hQ hC)
    (f : StackInGroupoids.Hom Q (schemeStack (splitTorusOver S₀ (ULift.{0} (Fin 1))).X.left))
    (χ : TauCeti.SplitTorus.characterGroup (Fin 1)) 
    (δ : 𝟙_ (DifferentialStackModules (schemeStack (Spec T))) ⟶ 𝟙_ _) (r₀ : T)
    (hd : let V := IdAt (Spec T)
          δ.val.app (op V) (1 : (structureSheafCommRing (Sch (Spec T))).obj.obj (op V)) =
            (toSheafify (etaleTopology (Sch (Spec T))) (structurePresheaf (Sch (Spec T)))).app (op V)
              ((representedGlobalSectionsEvaluation (Spec T)).symm ((Scheme.ΓSpecIso T).inv r₀)))
    (hr₀ : let z := ((t.vcomp f).app ⟨op (Spec T)⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩
          (Scheme.ΓSpecIso T).inv r₀ = (Scheme.Γ.map z.down.as.op) (splitTorusMonomial S₀ χ)) :
    let σ := derivedUnitAction (Z := Q) (dmMonomialEndo f χ) K
    let L := dmStackDerivedPullback t hQ DM[Spec T]
    let H := DerivedCategory.homologyFunctor (DifferentialStackModules (schemeStack (Spec T))) (-1)
    let a := bigJFixed_loop_map hQ hC hC (𝟙 _) ((Bicategory.leftUnitor q) ≪≫ η ≪≫ (Bicategory.rightUnitor q).symm) G G
    let f := bigJFixed_loop_map hQ hC hS g ((Bicategory.leftUnitor q) ≪≫ d) G B
    (∃ x, k ≫ f = x ≫ (RelativeDmCotangentDescent hN hQ hS hS v (r ≫ v) r (𝟙 _) (Bicategory.rightUnitor (r ≫ v)).symm E B).val) →
    ∀ F : 𝟙_ _ ≅ H.obj ((dmStackDerivedPullback (show Sch (Spec T) ⟶ St Z from j) hZ DM[Spec T]).obj (P.cotangentObject hZ hY)),
      F.hom ≫ H.map (RelativeDmCotangentDescent hZ DM[Spec T] hY hR (show St Z ⟶ St Y from w) (show Sch (Spec T) ⟶ St R from s) (show Sch (Spec T) ⟶ St Z from j) (show St R ⟶ St Y from φ₂) c₂ P J).val =
        δ ≫ F.hom ≫ H.map (RelativeDmCotangentDescent hZ DM[Spec T] hY hR (show St Z ⟶ St Y from w) (show Sch (Spec T) ⟶ St R from s) (show Sch (Spec T) ⟶ St Z from j) (show St R ⟶ St Y from φ₁) c₁ P J).val →
      H.map (L.map (k ≫ a ≫ f)) = H.map (L.map (σ ≫ k ≫ f)) := by
  intro σ L H a f₀ hr F hF
  obtain ⟨leg⟩ := legs c₁ c₂
  exact bigJFixed_loop_fibre_test hN hQ hZ hS hY hR e c₁ c₂ E B P J hC η d leg ht hb G k f χ δ r₀ hd hr₀ hr F hF
end Stack
end HodgeAtoms
