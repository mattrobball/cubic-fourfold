module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Inseparable
public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.Sober
public import Mathlib.Data.Set.Card

public section

namespace HodgeAtoms

/-- Step 1 topology: in a nonempty T0 space with a basis of opens, an open
continuous map to a space with a generic point, with finite generic fibre,
has a basis open containing a unique point over the generic point, dense in
that basis open. -/
@[blueprint "generic_fibre_basis_open_unique_dense"]
theorem exists_basis_open_unique_generic_fibre_dense
    {D X : Type*} [TopologicalSpace D] [TopologicalSpace X] [T0Space D] [Nonempty D]
    {ℬ : Set (Set D)} (hℬ : TopologicalSpace.IsTopologicalBasis ℬ)
    {f : D → X} (hfopen : IsOpenMap f)
    {x : X} (hx : IsGenericPoint x Set.univ)
    (hfin : (f ⁻¹' {x}).Finite) :
    ∃ U ∈ ℬ, ∃ p ∈ U, f p = x ∧ (∀ q ∈ U, f q = x → q = p) ∧
      U ⊆ closure {p} ∧ IsPreirreducible U := by
  have hcl : closure ({x} : Set X) = Set.univ := isGenericPoint_def.mp hx
  have hmem : ∀ {O : Set X}, IsOpen O → O.Nonempty → x ∈ O := by
    intro O hO hOne
    by_contra hxO
    obtain ⟨y, hy⟩ := hOne
    have hsub : closure ({x} : Set X) ⊆ Oᶜ :=
      closure_minimal (by simpa using hxO) (isClosed_compl_iff.mpr hO)
    rw [hcl] at hsub
    exact (hsub (Set.mem_univ y)) hy
  have hmeets : ∀ {V : Set D}, IsOpen V → V.Nonempty → ∃ p ∈ V, f p = x := by
    intro V hV hVne
    have himgne : (f '' V).Nonempty := by
      obtain ⟨r, hr⟩ := hVne
      exact ⟨f r, r, hr, rfl⟩
    have hximg := hmem (hfopen V hV) himgne
    obtain ⟨p, hpV, hp⟩ := hximg
    exact ⟨p, hpV, hp⟩
  obtain ⟨p0, hp0⟩ := hmeets isOpen_univ Set.univ_nonempty
  obtain ⟨V0, hV0ℬ, hp0V0, -⟩ :=
    hℬ.exists_subset_of_mem_open (Set.mem_univ p0) isOpen_univ
  have hAne : {n : ℕ | ∃ U ∈ ℬ, U.Nonempty ∧ (f ⁻¹' {x} ∩ U).ncard = n}.Nonempty := by
    refine ⟨_, V0, hV0ℬ, ?_, rfl⟩
    exact ⟨p0, hp0V0⟩
  obtain ⟨U, hUℬ, hUne, hUcard⟩ := Nat.sInf_mem hAne
  have hUopen : IsOpen U := hℬ.isOpen hUℬ
  have hmin : ∀ {V : Set D}, V ∈ ℬ → V.Nonempty →
      (f ⁻¹' {x} ∩ U).ncard ≤ (f ⁻¹' {x} ∩ V).ncard := by
    intro V hVℬ hVne
    have hle := Nat.sInf_le (s := {n : ℕ | ∃ U ∈ ℬ, U.Nonempty ∧
      (f ⁻¹' {x} ∩ U).ncard = n}) ⟨V, hVℬ, hVne, rfl⟩
    rwa [hUcard]
  obtain ⟨p, hpU, hpf⟩ := hmeets hUopen hUne
  have hpS : p ∈ f ⁻¹' {x} ∩ U := ⟨by simpa using hpf, hpU⟩
  have huniqS : ∀ q ∈ f ⁻¹' {x} ∩ U, q = p := by
    intro q hq
    by_contra hqp
    have shrink : ∀ {a b : D} {W : Set D}, IsOpen W →
        a ∈ f ⁻¹' {x} ∩ U → b ∈ f ⁻¹' {x} ∩ U → a ∈ W → b ∉ W → False := by
      intro a b W hW ha hb haW hbW
      obtain ⟨V, hVℬ, haV, hVsub⟩ :=
        hℬ.exists_subset_of_mem_open (⟨ha.2, haW⟩ : a ∈ U ∩ W) (hUopen.inter hW)
      have hVsubU : V ⊆ U := fun z hz => (hVsub hz).1
      have hsub : f ⁻¹' {x} ∩ V ⊆ f ⁻¹' {x} ∩ U :=
        fun z hz => ⟨hz.1, hVsubU hz.2⟩
      have hssub : f ⁻¹' {x} ∩ V ⊂ f ⁻¹' {x} ∩ U :=
        ⟨hsub, fun hsup => hbW (hVsub (hsup hb).2).2⟩
      have hlt : (f ⁻¹' {x} ∩ V).ncard < (f ⁻¹' {x} ∩ U).ncard :=
        Set.ncard_lt_ncard hssub (hfin.subset Set.inter_subset_left)
      have hle := hmin hVℬ ⟨a, haV⟩
      exact absurd (lt_of_le_of_lt hle hlt) (lt_irrefl _)
    have hne : ¬ Inseparable q p := fun hins => hqp (T0Space.t0 hins)
    obtain ⟨W, hW, hWxor⟩ := not_inseparable_iff_exists_open.mp hne
    rcases hWxor with ⟨hqW, hpW⟩ | ⟨hpW, hqW⟩
    · exact shrink hW hq hpS hqW hpW
    · exact shrink hW hpS hq hpW hqW
  have hdense : U ⊆ closure {p} := by
    intro r hrU
    by_contra hrcl
    have hopen2 : IsOpen (U \ closure {p}) := hUopen.sdiff isClosed_closure
    obtain ⟨q, hq2, hqf⟩ := hmeets hopen2 ⟨r, hrU, hrcl⟩
    have hqS : q ∈ f ⁻¹' {x} ∩ U := ⟨by simpa using hqf, hq2.1⟩
    have hqp : q = p := huniqS q hqS
    rw [hqp] at hq2
    exact hq2.2 (subset_closure (Set.mem_singleton _))
  have hpre : IsPreirreducible U := by
    intro u v hu hv huU hvU
    obtain ⟨a, haU, hau⟩ := huU
    obtain ⟨b, hbU, hbv⟩ := hvU
    have hpu : p ∈ u := by
      obtain ⟨z, hzu, hzp⟩ := (mem_closure_iff.mp (hdense haU)) u hu hau
      rw [Set.mem_singleton_iff] at hzp
      cases hzp
      exact hzu
    have hpv : p ∈ v := by
      obtain ⟨z, hzv, hzp⟩ := (mem_closure_iff.mp (hdense hbU)) v hv hbv
      rw [Set.mem_singleton_iff] at hzp
      cases hzp
      exact hzv
    exact ⟨p, hpU, hpu, hpv⟩
  refine ⟨U, hUℬ, p, hpU, hpf, ?_, hdense, hpre⟩
  intro q hqU hqf
  exact huniqS q ⟨by simpa using hqf, hqU⟩

end HodgeAtoms
