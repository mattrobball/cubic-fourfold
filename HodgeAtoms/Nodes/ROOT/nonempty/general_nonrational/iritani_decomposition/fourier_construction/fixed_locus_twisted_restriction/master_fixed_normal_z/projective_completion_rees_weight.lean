module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.projective_completion_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.tautological_conormal_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.conormal_square_zero_and_linE
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.projective_completion_pullback_proj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.projective_completion_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.weight_comp_iso
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules Opposite
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj
namespace HodgeAtoms
set_option quotPrecheck false
local notation "pback" => Scheme.Modules.pullback
set_option backward.isDefEq.respectTransparency false in
theorem projectiveCompletion_weight_of_reesQuot {Base : Scheme.{0}}
    {G : Over Base} [GrpObj G] [Flat G.hom]
    {Z D₀ D : Over Base} [ModObj G D₀] [ModObj G D]
    (s₀ : Z ⟶ D₀) [IsClosedImmersion s₀.left] (eD : D₀ ≅ D) [IsModHom G eD.hom]
    (C₀ : Z.left.Modules) (hC : Scheme.Modules.isFiniteLocallyFree Z.left C₀)
    (hE : Scheme.Modules.isFiniteLocallyFree Z.left (SheafOfModules.dual C₀ ⊞ 𝟙_ Z.left.Modules)) :
    let C : FiniteLocallyFreeSheaf Z.left := ⟨C₀, hC⟩
    let s := s₀ ≫ eD.hom
    let N : Z.left.Modules := SheafOfModules.dual C₀
    let O := 𝟙_ Z.left.Modules
    let E := N ⊞ O
    let Eflf : FiniteLocallyFreeSheaf Z.left := ⟨E, hE⟩
    let V := Stack.dualQuasicoherent Eflf
    let F : Z.left.Modules := SheafOfModules.dual E
    letI : F.IsQuasicoherent :=
      letI : F.IsLocallyFree := Eflf.dual.property.1
      inferInstance
    let p := F.projectiveBundleπ
    letI : ModObj G Z := ModObj.trivialAction G Z
    ∀ [IsModHom G s₀] (eHat : D.left ≅ F.projectiveBundle)
      (πZ : D.left ⟶ Z.left) (hp : eHat.hom ≫ p = πZ) (_hsπ : s.left ≫ πZ = 𝟙 Z.left)
      (M : D.left.Modules) (R : (pback πZ).obj F ⟶ M) (_ : Epi R)
      (iso : M ≅ ((InvertibleSheaf.pullback eHat.hom).obj (Stack.schemeTautologicalO1 V)).obj),
      R ≫ iso.hom = (pullbackCongr hp.symm).hom.app F ≫
        (pullbackComp eHat.hom p).inv.app F ≫ (pback eHat.hom).map (Stack.schemeDegreeOneQuotient Eflf) →
      (pback s.left).map ((pback πZ).map (C.evalIso.hom.hom ≫
        (MonoidalClosed.pre (biprod.fst (X := N) (Y := O))).app O) ≫ R) = 0 →
      ((pback s.left).obj M ≅ O) →
    let θ := eHat.hom ≫ p
    let tline := Stack.schemeTautologicalLine V
    let B := (InvertibleSheaf.pullback eHat.hom).obj tline
    let inclusion : B.obj ⟶ (pback θ).obj E :=
      eqToHom (InvertibleSheaf.pullback_obj_obj eHat.hom tline) ≫
        (pback eHat.hom).map (Stack.schemeTautologicalIncl Eflf) ≫
        (Scheme.Modules.pullbackComp eHat.hom p).hom.app E
    let a := (ModObj.smul (M := G) (X := D)).left
    let b := (snd G D).left
    ∀ (hbase : a ≫ θ = b ≫ θ)
      (linB : (pback a).obj B.obj ⟶ (pback b).obj B.obj)
      (linE : (pback a).obj ((pback θ).obj E) ⟶ (pback b).obj ((pback θ).obj E))
      (w : Γ(G.left, ⊤)),
      let compare (F : Z.left.Modules) :=
        (pullbackComp a θ).hom.app F ≫ (pullbackCongr hbase).hom.app F ≫
          (pullbackComp b θ).inv.app F
      let jN := (pback θ).map (biprod.inl : N ⟶ N ⊞ O)
      let jO := (pback θ).map (biprod.inr : O ⟶ N ⊞ O)
      (pback a).map inclusion ≫ linE = linB ≫ (pback b).map inclusion →
      (pback a).map jN ≫ linE = compare N ≫ (pback b).map jN →
      (pback a).map jO ≫ linE = compare O ≫
        globalSectionsSmul _ ((fst G D).left.appTop w) ≫ (pback b).map jO →
      let q := (snd G Z).left
      ∃ (u : Z.left ⟶ F.projectiveBundle) (hu : IsClosedImmersion u) (h : u ≫ p = 𝟙 Z.left)
        (hn : (pback u).map (Stack.schemeTautologicalIncl Eflf ≫ (pback p).map biprod.fst) = 0)
        (ho : IsIso ((pback u).map (Stack.schemeTautologicalIncl Eflf ≫ (pback p).map biprod.snd)))
        (e : letI := hu; u.conormal.obj ≅ s₀.left.conormal.obj),
        letI := hu
        let ψ := projectiveCompletionZeroConormalMap C hE u h hn ho ≫ e.hom
        (pback q).map ψ ≫ (equivariantConormalPullbackIso (G := G) s₀).hom =
          globalSectionsSmul ((pback q).obj C.obj) ((fst G Z).left.appTop w) ≫ (pback q).map ψ := by
  intro C s N O E Eflf V F p
  let : ModObj G Z := ModObj.trivialAction G Z
  intro hs eHat πZ hp hsπ M R hR iso hq hz eM θ tline B inclusion a b
    hbase linB linE w compare jN jO hi hn ho q
  have hcl : IsClosedImmersion s.left := IsClosedImmersion.comp s₀.left eD.hom.left
  have : IsModHom G s := inferInstance
  have hsθ : s.left ≫ θ = 𝟙 Z.left := (congrArg (s.left ≫ ·) hp).trans hsπ
  obtain ⟨hN, hO⟩ := pullback_projN_zero_and_projO_iso C hE eHat πZ hp s.left hsπ M R hR iso hq hz eM
  obtain ⟨e, he⟩ := projectiveCompletion_equivariant_conormal (G := G) C hE eHat s hsθ hN hO
    hbase linB linE w hi hn ho
  have hu := IsClosedImmersion.comp s.left eHat.hom
  have h : (s.left ≫ eHat.hom) ≫ p = 𝟙 Z.left := by rw [Category.assoc]; exact hsθ
  let φ := projectiveCompletionZeroConormalMap C hE (s.left ≫ eHat.hom) h hN hO
  obtain ⟨β, hβ⟩ := equivariantConormalWeight_comp_iso (G := G) s₀ eD
    (φ ≫ e.hom) ((fst G Z).left.appTop w) he
  refine ⟨s.left ≫ eHat.hom, hu, h, hN, hO, e ≪≫ β, ?_⟩
  change (pback q).map (φ ≫ e.hom ≫ β.hom) ≫ (equivariantConormalPullbackIso (G := G) s₀).hom =
    globalSectionsSmul ((pback q).obj C.obj) ((fst G Z).left.appTop w) ≫ (pback q).map (φ ≫ e.hom ≫ β.hom)
  rw [← Category.assoc φ]
  exact hβ

end HodgeAtoms
